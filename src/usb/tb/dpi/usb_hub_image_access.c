// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// Model-local VCS MHPI/VHPI access to the live hub descriptor signal.
// See docs/hub_image_loader.md for the supported API and qualification boundary.
#include <stdint.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include "mhpi_user.h"
#include "vhpi_user.h"

#if UINT_MAX != 0xffffffffu
#error "Hub image DPI requires a 32-bit C unsigned matching SV int unsigned"
#endif

typedef struct {
    vhpiHandleT region;
    vhpiHandleT array;
    vhpiHandleT *word;
    char *native_name;
    unsigned count;
    vhpiEnumT zero;
    vhpiEnumT one;
} usb_hub_image_native;

// DPI functions are synchronous; copy this diagnostic before the next native call.
static char last_error[768];

// Capture the immediately preceding VHPI error before another call clears it.
static int native_error(const char *operation)
{
    vhpiErrorInfoT error = {0};
    int count = vhpi_chk_error(&error);
    if (count == 0) return 0;
    snprintf(last_error, sizeof(last_error), "%s: native_errors=%d severity=%d detail=%.400s code=%.160s",
             operation, count, (int)error.severity,
             error.message && error.message[0] ? error.message : "(not supplied)",
             error.str && error.str[0] ? error.str : "(not supplied)");
    return 1;
}

// Reject an unsupported object/geometry without issuing speculative lookups.
static int reject(const char *reason)
{
    snprintf(last_error, sizeof(last_error), "%s", reason);
    return 0;
}

// Check release status and preserve an earlier failure if cleanup itself also fails.
static int release_native(vhpiHandleT *handle)
{
    char prior[sizeof(last_error)], cleanup[sizeof(last_error)];
    vhpiHandleT owned;
    int status, error;
    if (!*handle) return 1;
    owned = *handle;
    *handle = NULL;
    memcpy(prior, last_error, sizeof(prior));
    status = vhpi_release_handle(owned);
    error = native_error("vhpi_release_handle");
    if (status == 0 && !error) return 1;
    if (!error) reject("vhpi_release_handle returned failure");
    if (prior[0]) {
        memcpy(cleanup, last_error, sizeof(cleanup));
        snprintf(last_error, sizeof(last_error), "%.480s; cleanup: %.250s", prior, cleanup);
    }
    return 0;
}

// Acquire the exact mixed-language instance, then transfer ownership of its typed VHPI subhandle.
static vhpiHandleT acquire_vhdl_region(const char *instance_path)
{
    char *lookup_name;
    mhpiHandleT mixed;
    vhpiHandleT region;
    int pli;
    lookup_name = (char *)malloc(strlen(instance_path) + 1u);
    if (!lookup_name) { reject("mixed-instance name allocation failed"); return NULL; }
    strcpy(lookup_name, instance_path);
    // Same initialization and handle conversion as the supported UVM VCSMX backend.
    mhpi_initialize('.');
    mixed = mhpi_handle_by_name(lookup_name, NULL);
    free(lookup_name);
    if (!mixed) {
        reject("MHPI exact mixed-instance lookup returned NULL; no alternate path or VHPI root lookup attempted");
        return NULL;
    }
    pli = mhpi_get(mhpiPliP, mixed);
    if (pli != mhpiVhpiPli) {
        snprintf(last_error, sizeof(last_error), "exact mixed instance is not VHPI: pli=%d expected=%d", pli, (int)mhpiVhpiPli);
        mhpi_release_handle(mixed);
        return NULL;
    }
    region = (vhpiHandleT)mhpi_get_vhpi_handle(mixed);
    // The documented parent-only release leaves the VHPI subhandle owned by this adapter.
    mhpi_release_parent_handle(mixed);
    if (!region) reject("MHPI VHDL instance returned a NULL VHPI subhandle");
    return region;
}

// Release only handles and host storage; no native value is held by this adapter.
static int dispose(usb_hub_image_native *memory)
{
    unsigned index;
    int ok = 1;
    if (!memory) return 1;
    if (memory->word) {
        for (index = 0; index < memory->count; ++index)
            if (!release_native(&memory->word[index])) ok = 0;
        free(memory->word);
    }
    if (!release_native(&memory->array)) ok = 0;
    if (!release_native(&memory->region)) ok = 0;
    free(memory->native_name);
    free(memory);
    return ok;
}

// Validate a one-dimensional constrained array in declaration order.
static int check_range(vhpiHandleT object, int left, int right, int ascending)
{
    vhpiHandleT subtype = NULL, base = NULL, range = NULL;
    vhpiOneToManyT relation;
    int kind, observed_left, observed_right, observed_up, ok = 0;
    base = vhpi_handle(vhpiBaseType, object);
    if (native_error("base type") || !base) goto done;
    kind = vhpi_get(vhpiKindP, base);
    if (native_error("base kind") || kind != vhpiArrayTypeDeclK) goto done;
    kind = vhpi_get(vhpiNumDimensionsP, base);
    if (native_error("array dimensions") || kind != 1) goto done;
    subtype = vhpi_handle(vhpiSubtype, object);
    if (native_error("array subtype") || !subtype) goto done;
    kind = vhpi_get(vhpiKindP, subtype);
    if (native_error("subtype kind")) goto done;
    if (kind == vhpiArrayTypeDeclK) relation = vhpiIndexConstraints;
    else if (kind == vhpiSubtypeIndicK || kind == vhpiSubtypeDeclK) relation = vhpiConstraints;
    else goto done;
    range = vhpi_handle_by_index(relation, subtype, 0);
    if (native_error("array constraint") || !range) goto done;
    kind = vhpi_get(vhpiKindP, range);
    if (native_error("constraint kind") || kind != vhpiIntRangeK) goto done;
    observed_left = vhpi_get(vhpiLeftBoundP, range);
    if (native_error("left bound")) goto done;
    observed_right = vhpi_get(vhpiRightBoundP, range);
    if (native_error("right bound")) goto done;
    observed_up = vhpi_get(vhpiIsUpP, range);
    if (native_error("range direction")) goto done;
    ok = observed_left == left && observed_right == right && observed_up == ascending;
    if (!ok) {
        snprintf(last_error, sizeof(last_error), "range mismatch: expected=%d:%d up=%d actual=%d:%d up=%d",
                 left, right, ascending, observed_left, observed_right, observed_up);
    }
done:
    if (!ok && last_error[0] == '\0') reject("array shape/direction does not match the selected hub ABI");
    if (!release_native(&range)) ok = 0;
    if (!release_native(&subtype)) ok = 0;
    if (!release_native(&base)) ok = 0;
    return ok;
}

// Discover the actual std_ulogic enumeration positions, rather than host integer encodings.
static int get_logic_codes(usb_hub_image_native *memory)
{
    vhpiHandleT bit = NULL, base = NULL, literal = NULL;
    int index, count, position, kind, found_zero = 0, found_one = 0, ok = 0;
    unsigned seen_positions = 0;
    const char *name;
    bit = vhpi_handle_by_index(vhpiIndexedNames, memory->word[0], 0);
    if (native_error("word scalar") || !bit) goto done;
    kind = vhpi_get(vhpiKindP, bit);
    if (native_error("word scalar kind") || kind != vhpiIndexedNameK) goto done;
    kind = vhpi_get(vhpiIsScalarP, bit);
    if (native_error("word scalar shape") || kind != 1) goto done;
    base = vhpi_handle(vhpiBaseType, bit);
    if (native_error("scalar base") || !base) goto done;
    kind = vhpi_get(vhpiKindP, base);
    if (native_error("scalar base kind") || kind != vhpiEnumTypeDeclK) goto done;
    name = vhpi_get_str(vhpiNameP, base);
    if (native_error("scalar type name") || !name || strcasecmp(name, "std_ulogic") != 0) goto done;
    count = vhpi_get(vhpiNumLiteralsP, base);
    if (native_error("logic literal count") || count != 9) goto done;
    for (index = 0; index < count; ++index) {
        literal = vhpi_handle_by_index(vhpiEnumLiterals, base, index);
        if (native_error("logic literal") || !literal) goto done;
        kind = vhpi_get(vhpiKindP, literal);
        if (native_error("logic literal kind") || kind != vhpiEnumLiteralK) goto done;
        position = vhpi_get(vhpiPositionP, literal);
        if (native_error("logic literal position")) goto done;
        if (position < 0 || position >= count || (seen_positions & (1u << position))) {
            reject("logic enumeration has an invalid/duplicate positional value"); goto done;
        }
        seen_positions |= 1u << position;
        name = vhpi_get_str(vhpiStrValP, literal);
        if (native_error("logic literal text") || !name) goto done;
        // Interpret the literal text, not an assumed native ordinal for binary zero/one.
        if (strcmp(name, "0") == 0 || strcmp(name, "'0'") == 0) {
            if (found_zero) { reject("duplicate binary-zero literal"); goto done; }
            memory->zero = (vhpiEnumT)position;
            found_zero = 1;
        }
        if (strcmp(name, "1") == 0 || strcmp(name, "'1'") == 0) {
            if (found_one) { reject("duplicate binary-one literal"); goto done; }
            memory->one = (vhpiEnumT)position;
            found_one = 1;
        }
        if (!release_native(&literal)) goto done;
    }
    ok = found_zero && found_one && memory->zero != memory->one && seen_positions == ((1u << count) - 1u);
done:
    if (!ok && last_error[0] == '\0') reject("word element is not the supported std_ulogic enumeration");
    if (!release_native(&literal)) ok = 0;
    if (!release_native(&base)) ok = 0;
    if (!release_native(&bit)) ok = 0;
    return ok;
}

// Expose one diagnostic string; SV copies it immediately on failure.
const char *usb_hub_image_native_error(void)
{
    return last_error;
}

// Identify the model-local bridge ABI independently of the SV package's expected version.
int usb_hub_image_native_abi(void)
{
    return 3;
}

// Return the actual native full name captured from the resolved signal.
const char *usb_hub_image_native_name(void *context)
{
    usb_hub_image_native *memory = (usb_hub_image_native *)context;
    return memory && memory->native_name ? memory->native_name : "";
}

// Resolve ep0_mem only inside the exact typed mixed instance, before any deposit.
void *usb_hub_image_native_open(const char *instance_path, unsigned count)
{
    usb_hub_image_native *memory;
    vhpiHandleT scope;
    char leaf_name[] = "ep0_mem";
    const char *name;
    unsigned index;
    int kind, size, same_scope, failed_word = -1;
    last_error[0] = '\0';
    if (!instance_path || instance_path[0] == '\0') {
        reject("native lookup requires one exact mixed-language instance path");
        return NULL;
    }
    if (count <= 15 || count > 0x100000u) {
        reject("invalid native array path/capacity");
        return NULL;
    }
    memory = (usb_hub_image_native *)calloc(1, sizeof(*memory));
    if (!memory) { reject("native context allocation failed"); return NULL; }
    memory->count = count;
    memory->word = (vhpiHandleT *)calloc(count, sizeof(*memory->word));
    if (!memory->word) { reject("native word handle allocation failed"); goto fail; }
    memory->region = acquire_vhdl_region(instance_path);
    if (!memory->region) goto fail;
    kind = vhpi_get(vhpiKindP, memory->region);
    if (native_error("bridged VHDL region kind")) goto fail;
    if (kind != vhpiCompInstStmtK && kind != vhpiRootInstK) {
        reject("bridged handle is not a VHDL instance region"); goto fail;
    }
    memory->array = vhpi_handle_by_name(leaf_name, memory->region);
    if (native_error("exact instance-relative ep0_mem lookup")) goto fail;
    if (!memory->array) {
        reject("exact VHDL instance obtained but its ep0_mem lookup returned NULL; no alternate object tried"); goto fail;
    }
    kind = vhpi_get(vhpiKindP, memory->array);
    if (native_error("array kind")) goto fail;
    if (kind != vhpiSigDeclK) { reject("target is not a VHDL signal"); goto fail; }
    kind = vhpi_get(vhpiIsForcedP, memory->array);
    if (native_error("array hold status")) goto fail;
    if (kind != 0) { reject("array has a held value"); goto fail; }
    name = vhpi_get_str(vhpiNameP, memory->array);
    if (native_error("array name")) goto fail;
    if (!name || strcasecmp(name, "ep0_mem") != 0) {
        reject("target is not the ep0_mem signal"); goto fail;
    }
    name = vhpi_get_str(vhpiFullNameP, memory->array);
    if (native_error("array full name")) goto fail;
    if (!name || name[0] == '\0') { reject("resolved signal has no native identity"); goto fail; }
    memory->native_name = (char *)malloc(strlen(name) + 1u);
    if (!memory->native_name) { reject("native identity allocation failed"); goto fail; }
    strcpy(memory->native_name, name);
    scope = vhpi_handle(vhpiImmScope, memory->array);
    if (native_error("array enclosing region")) {
        release_native(&scope);
        goto fail;
    }
    if (!scope) { reject("ep0_mem has no enclosing instance region"); goto fail; }
    same_scope = vhpi_compare_handles(scope, memory->region);
    if (native_error("array region identity")) { release_native(&scope); goto fail; }
    if (!release_native(&scope)) goto fail;
    if (same_scope != 1) { reject("ep0_mem does not belong to the exact bridged VHDL instance"); goto fail; }
    size = vhpi_get(vhpiSizeP, memory->array);
    if (native_error("array scalar size")) goto fail;
    if (size != (int)(count * 32u)) {
        reject("native array scalar count differs from capacity * 32"); goto fail;
    }
    if (!check_range(memory->array, 0, (int)count - 1, 1)) goto fail;
    for (index = 0; index < count; ++index) {
        failed_word = (int)index;
        memory->word[index] = vhpi_handle_by_index(vhpiIndexedNames, memory->array, (int)index);
        if (native_error("indexed word lookup") || !memory->word[index]) goto fail;
        kind = vhpi_get(vhpiKindP, memory->word[index]);
        if (native_error("indexed word kind") || kind != vhpiIndexedNameK) goto fail;
        if (!check_range(memory->word[index], 31, 0, 0)) goto fail;
        size = vhpi_value_size(memory->word[index], vhpiEnumVecVal);
        if (native_error("word vector buffer size")) goto fail;
        if (size != (int)(32u * sizeof(vhpiEnumT))) {
            reject("word enum-vector geometry is not 32 scalars"); goto fail;
        }
        kind = vhpi_get(vhpiIsForcedP, memory->word[index]);
        if (native_error("word hold status")) goto fail;
        if (kind != 0) { reject("word has a held value"); goto fail; }
    }
    failed_word = 0;
    if (!get_logic_codes(memory)) goto fail;
    return memory;
fail:
    if (!last_error[0]) reject("native handle qualification failed");
    if (failed_word >= 0) {
        char saved_error[sizeof(last_error)];
        memcpy(saved_error, last_error, sizeof(saved_error));
        snprintf(last_error, sizeof(last_error), "word=%d: %.700s", failed_word, saved_error);
    }
    dispose(memory);
    return NULL;
}

// Reject an external hold on either the complete signal or this indexed signal word.
static int word_is_unheld(usb_hub_image_native *memory, unsigned index)
{
    int status;
    status = vhpi_get(vhpiIsForcedP, memory->array);
    if (native_error("array hold status")) return 0;
    if (status != 0) return reject("actual array has a held value");
    status = vhpi_get(vhpiIsForcedP, memory->word[index]);
    if (native_error("word hold status")) return 0;
    if (status != 0) return reject("actual word has a held value");
    return 1;
}

// Read the actual word; non-binary enum values are returned in a separate unknown mask.
int usb_hub_image_native_peek(void *context, unsigned index, unsigned *data, unsigned *unknown)
{
    usb_hub_image_native *memory = (usb_hub_image_native *)context;
    vhpiEnumT bits[32];
    vhpiValueT value;
    unsigned position, result = 0, mask = 0;
    int status;
    last_error[0] = '\0';
    if (!memory || index >= memory->count || !data || !unknown) return reject("invalid native peek arguments");
    if (!word_is_unheld(memory, index)) return 0;
    memset(&value, 0, sizeof(value));
    value.format = vhpiEnumVecVal;
    value.bufSize = (int)sizeof(bits);
    value.value.enums = bits;
    status = vhpi_get_value(memory->word[index], &value);
    if (native_error("peek value")) return 0;
    if (status != 0 || value.numscalars != 32) {
        snprintf(last_error, sizeof(last_error), "native peek returned status=%d scalars=%d expected=32", status, (int)value.numscalars);
        return 0;
    }
    for (position = 0; position < 32; ++position) {
        result <<= 1;
        mask <<= 1;
        if (bits[position] == memory->one) result |= 1u;
        else if (bits[position] != memory->zero) mask |= 1u;
    }
    *data = result;
    *unknown = mask;
    return 1;
}

// Only non-CSR words can be changed. ForcePropagate is explicitly non-held in VCS VHPI.
int usb_hub_image_native_deposit(void *context, unsigned index, unsigned data)
{
    usb_hub_image_native *memory = (usb_hub_image_native *)context;
    vhpiEnumT bits[32];
    vhpiValueT value;
    unsigned position;
    int status;
    last_error[0] = '\0';
    if (!memory || index >= memory->count) return reject("native deposit index is outside the actual array");
    if (index == 12 || index == 13 || index == 15) return reject("native CSR deposit is forbidden");
    if (!word_is_unheld(memory, index)) return 0;
    // Both dimensions were checked: words ascend, vector positions run from bit 31 to bit 0.
    for (position = 0; position < 32; ++position)
        bits[position] = ((data >> (31u - position)) & 1u) ? memory->one : memory->zero;
    memset(&value, 0, sizeof(value));
    value.format = vhpiEnumVecVal;
    value.bufSize = (int)sizeof(bits);
    value.numscalars = 32;
    value.value.enums = bits;
    status = vhpi_put_value(memory->word[index], &value, vhpiForcePropagate);
    if (native_error("propagating non-held deposit")) return 0;
    if (status != 0) {
        snprintf(last_error, sizeof(last_error), "vhpi_put_value returned failure status=%d", status);
        return 0;
    }
    return 1;
}

// Destroy one session after all load/check operations have drained.
int usb_hub_image_native_close(void *context)
{
    last_error[0] = '\0';
    return dispose((usb_hub_image_native *)context);
}
