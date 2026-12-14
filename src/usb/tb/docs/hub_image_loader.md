# Hub image initialization and native access

The nominal common initializer selects MEMORY/LOCAL_MEMORY.
Explicit FRONTDOOR/FRONTDOOR_READBACK remains available for directed programming coverage and rollback.
Its per-word programming/readback implementation is in `sequences/usb_hub_image_frontdoor_seq.svh`.
That sequence owns frontdoor request validation, disabled-state checks, progress and completion checks.
It retains the shared `usb_hub_image_checker` for word comparisons.
With a lifetime token, it submits checked counts to `usb_hub_image_access` before reporting completion;
the service retains reset-epoch validity, ownership, readiness and authorization.
Without a token, standalone programming/readback or readback-only completion remains available.
`usb_hub_image` remains the only canonical descriptor serializer.
Native access is lazy and is requested only by the common MEMORY entry.
Hub_bypass, OCP and disabled-hub scratch tests do not acquire a native array handle.

## Topology and compound fixture

`hub_bypass` names the topology selected by `usb_env_cfg.hub_enabled=0`. The default is `hub_enabled=1`; OCP tests keep `hub_enabled=0` because firmware enables the hub.
The existing `+usb_hub=0|1` selection remains unchanged; there is no separate bypass CLI flag.
Scenarios require this topology with `require_hub_bypass()` and `HUB_BYPASS_REQUIRED`.
The requirement validates configuration without changing it.

The compound fixture retains two embedded non-removable ports even when only DEV0 is active.
USB2 section 11.23.2.1/Table 11-13 requires wHubCharacteristics D2=1 for this topology.
Its hub class descriptor is `09 29 02 0d 00 01 00 06 ff`: characteristics `0x000d`
retain individual power/over-current reporting, and DeviceRemovable `0x06` identifies both embedded functions.
The same serializer supplies HS/FS and memory/frontdoor initialization.

## Native boundary and build

`usb_hub_image_access` owns the exact mixed-language instance binding, VHPI object identity/lifetime, CSR exclusions, native status normalization, snapshots and reset-result validity.
The native adapter accepts only the live `ep0_mem` signal, the selected capacity, ascending word range, descending 32-bit words and the actual std_ulogic enumeration.
It resolves all indexed elements before the first write.
It never searches by substring, writes a mirror, deposits to words 12/13/15, or places a value on hold.
Unknown/non-binary data or a held object fails qualification/checking.
Native API failure text is copied at the service boundary.
The native adapter uses one model-local MHPI-to-VHPI route from its SV DPI entry:

1. `mhpi_initialize('.')` and `mhpi_handle_by_name` resolve the exact source instance `usb_top_tb.dut.u_hub_compound.usb_ep0_hub_descr_1`.
2. `mhpi_get(mhpiPliP, ...)` must report `mhpiVhpiPli` before `mhpi_get_vhpi_handle` obtains the instance's typed VHPI region.
3. `vhpi_handle_by_name("ep0_mem", region)` resolves only the known signal in that region; `vhpi_compare_handles` verifies its enclosing scope is that exact region.

The MHPI wrapper is released with `mhpi_release_parent_handle`, which explicitly leaves its VHPI subhandle alive.
The service owns that subhandle, the array and indexed handles until native close; it releases each through the corresponding native API.
It captures/logs the actual VHPI full name rather than inventing a mixed-design VHPI-root spelling.
There is no global VHPI-root dependency, sibling traversal, alternate path, data-write fallback or automatic retry.
ABI 3 is checked against an actual native function before lookup.
An environment instance can configure `hub_image_access.native_instance_path` through `uvm_config_db#(string)` for another explicit instance of the same ABI.
There is no arbitrary-path CLI write facility.

The standalone model's `dpi_compile.files` registers `dpi/usb_hub_image_access.c`.
Playbook compiles it into the same per-model DPI library used by the existing framework DPI flow.
No shared UVM source, global compile flag, environment setup or RTL change is needed by this candidate.
The HDL `.vf` includes the control interface before the package; the native companion `usb_top_tb.dpi.vf` lists C sources separately and must not be passed to the HDL analyzer.
Matching linking, package freshness and integration remain parent build/runtime gates.

Supported API references are the installed VCS Y-2026.03-SP1 C Language Interface Reference Guide:

- Static Design Access, Access by Name Lookup: exact instance-relative VHPI names.
- VHPI Functions Reference: `vhpi_handle_by_name`, `vhpi_handle_by_index`, `vhpi_get`, `vhpi_get_str`, `vhpi_handle`, `vhpi_compare_handles`, `vhpi_get_value`, `vhpi_put_value`, `vhpi_value_size`, `vhpi_chk_error`, `vhpi_release_handle`.
- VHPI Information Model: SigDecl, IndexedName, ArrayTypeDecl, SubtypeDecl/SubtypeIndic, IntRange, EnumLiteral/EnumTypeDecl.
- Dynamic Value Access, Vector Handling and Immediate Update: explicitly sized enum vectors and `vhpiForcePropagate`, which propagates a deposit without holding it against subsequent RTL writes.

The installed documentation root is `<vcs-root>/doc/UserGuide/html/vcs_clang_inter_refguide/`.
The installed VCS public API header `<vcs-mx-root>/linux64/include/mhpi_user.h` documents the MHPI initialization, exact lookup, PLI-kind check, VHPI conversion and parent-only release.
The bound UVM `src/dpi/uvm_hdl_vcs.c` VCSMX branch supplies direct SV-DPI mixed-handle prior art (`uvm_hdl_read`, including the dot-delimiter option).
The VCS User Guide, Using SystemVerilog, Accessing HDL Registers Through UVM Backdoor, describes the required native read/write debug access, already covered by this model's `-debug_access+all`.
The adapter includes the simulator header and calls its supported native APIs directly; it does not compile UVM with `VCSMX` or change the shared backend.
VHPI get/put use zero for success; the native wrapper normalizes success to one and the SV service returns a checked Boolean/result.
The framework's `fw_extensions` `dpi_compile.files` and existing UVM native code provide the model-local C compilation/direct native-call prior art.
The current VPI-only UVM library is not changed or used to reach VHDL storage.

## Native API audit

The following requirements are from the installed C Interface Reference Guide's VHPI Functions Reference, VHPI Information Model and Dynamic Value Access sections.
MHPI ownership is defined by the installed public header cited above.
All value access is to one indexed signal word, never to the two-level complete array or to a type/literal declaration.

| Native object/API | Checked contract |
| --- | --- |
| Exact MHPI instance | Explicit delimiter, one exact source path, non-NULL handle, VHPI PLI kind, typed non-NULL subhandle. Parent-only wrapper release retains native ownership. |
| Region and array | Region is CompInstStmt/RootInst; relative leaf is SigDecl. Name/full-name/size/hold properties and ImmScope apply to SigDecl. Native scope comparison returns 1 for the same object. |
| Array and word types | Base handle must be ArrayTypeDecl before NumDimensions. Subtype class selects IndexConstraints or Constraints. Constraint must be IntRange before left/right/direction queries. |
| Indexed word/bit | IndexedNames is an ordered position relationship. Word and scalar element must be IndexedName; scalar flag is checked before interpreting the bit's base type. |
| Logic enum type | Base must be EnumTypeDecl before Name/NumLiterals; selected std_ulogic type has nine literals. |
| Logic enum literal | Kind must be EnumLiteral. PositionP supplies its actual ordinal; **StrValP**, not NameP, supplies its text. Positions must be in range and unique. Binary literal content, optionally quoted as a VHDL character literal, identifies zero/one; no numeric std_logic code is assumed. |
| Vector buffer | ValueSize(EnumVecVal) is queried for every actual word and must equal 32 enum elements. Each read/write uses that format, byte-sized BufSize and a live local enum buffer; reads must return zero native status and 32 scalars. |
| Bit/index order | Outer range is 0 to capacity-1; each word is 31 downto 0. Ordered position zero is the declared left end. The buffer is traversed left to right with the first bit mapped to bit 31, consistent with the VCSMX UVM vector conversion. |
| Deposit/hold | Only non-CSR indices can be deposited. Both whole-signal and selected-word hold status must be clear. ForcePropagate is non-held. |
| Status/error | GetValue/PutValue/ReleaseHandle use zero-success; handle lookup uses NULL-failure; CompareHandles uses one-equal. ChkError is called immediately. Empty native text gets explicit operation/count/severity fallback; cleanup preserves the first failure. |
| Native string/handle lifetime | Temporary GetStr text is consumed or copied before another string query. Navigation handles are released once; release status/errors are checked. Local value buffers may expire after each native call. |
| Close/phase boundary | Native close returns checked success/failure, releases only handles/host memory and invalidates service readiness. It runs in check_phase, before the base test's report_phase pass decision. |

The MHPI wrong-PLI branch is already a rejected request.
Its documented release operation is used for cleanup; no undocumented MHPI release return convention is used to infer qualification success.
The installed VCSMX UVM vector-conversion implementation is supporting ordering evidence, not an independent mapping oracle.
The selected FRONTDOOR_READBACK policy independently compares every programmable word through architectural reads.
This audit is static API conformance, not a dynamic capability pass.

## Typed selection and common lifecycle

`+usb_hub_image_init=memory|frontdoor` selects the image transport.
`+usb_hub_image_verify=memory|frontdoor` is optional; omission selects local verification for MEMORY and bus readback for FRONTDOOR.
Duplicate/malformed selections, enum corruption and FRONTDOOR/LOCAL_MEMORY are rejected before environment construction.
Configuration copy/compare/print includes both modes.
Unused requested modes are not a loader-availability check: hub_bypass, generic scratch/AXI and OCP paths report the common image operation as N/A unless they actually invoke that entry.

The common coordinator retains architectural hub/child disconnect/disable, LPM capability, VBUS observation, separate PHY settle, DCON, native USB discovery, port audits and actual child initialization.
Start it before host/controller traffic or competing descriptor-store writers; the service serializes image/control ownership, not arbitrary unrelated AXI clients.
Only image transport/verification is selected.
MEMORY/LOCAL_MEMORY uses real storage and has no per-word image AXI traffic.
MEMORY/FRONTDOOR_READBACK is an explicit diagnostic readback policy.
FRONTDOOR/FRONTDOOR_READBACK keeps checked bus programming and full comparisons without invoking native capability.
CSR traffic and child packet-memory initialization remain architectural in all modes.

One result identity/reset epoch owns readiness.
The coordinator queries the service instead of retaining a sequence-local ready bit.
The standalone frontdoor sequence also checks its optional lifetime token.
Immutable fixture metadata from the one serializer carries VID/PID/current-speed protocol into the existing host's device-descriptor check.
Independent USB structural/speed checks and runtime discovery remain active.
This proves the selected device identity was consumed, not every descriptor or dispatch record.

## Production authorization and reset

Reset invalidates results/grants immediately.
Partial native work yields at safe per-word boundaries and cancels without continuing after reset.
Authorization is atomically rechecked when submission is armed and remains fenced through checked write response and architectural readback.
A late old-epoch completion cannot restore readiness or change the current result.

Unexpected actual TB reset while a control request can be queued/in flight, while frontdoor image work is pending, or during active common INIT is fail-stop at reset assertion (`USB_HUB_IMAGE_RESET`).
The testbench does not guess whether the native VIP purges/retries queued requests, and does not allow simulation to proceed to a post-reset stale enable/host operation.
This is not graceful active-USB reset/re-enumeration support.
Hub_bypass, generic AXI and OCP actors do not arm this common-image session policy.
The reset-observation VIF retains the existing top-level reset owner and time-zero bootstrap.
Stable co-resident CSR checks remain active throughout native loading.
The reusable image checker owns complete-word comparisons and counts.

## Enumeration profiles

The HS/FS both-device, DEV0-only and DEV1-only profiles use `usb_hub_init_test` and inherit the memory-only common default.
Runtime `+usb_active_devices=1/2/3` selects DEV0/DEV1/both; without an override both are selected.
Hub bypass and empty selections are rejected, not repaired.
Explicit HS/FS frontdoor selectors retain both-device defaults and FRONTDOOR/FRONTDOOR_READBACK.
All eight profiles enumerate the DUT hub and selected child controllers using native host discovery and DUT-facing checks.
They remain registered in L1/strict L1; L0 includes the HS both-device memory profile.
The derived address-randomization test still requires both children and rejects subset overrides.
