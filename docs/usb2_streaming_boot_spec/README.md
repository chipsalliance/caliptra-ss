# USB2 OCP Streaming Boot Enhancements - Microarchitecture Specification

Scope: the OCP Secure Firmware Recovery enhancements added to the Caliptra
Subsystem USB 2.0 device block (`third_party/usb2`). This document describes
*definitively how the hardware is implemented in RTL* and how *production*
firmware is expected to interact with it.

> Register reference note: the USB register reference is generated from
> SystemRDL and published at
> [Caliptra Subsystem Register Reference](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=).
> The source register definition is
> `third_party/usb2/systemrdl/usb_ocp_recovery_reg.rdl`.

---

## 1. Overview and use model

The USB2 block is a USB 2.0 device controller (PIE / DMA / register-interface
SIE) that Caliptra Subsystem uses for both standard USB scenarios and for OCP
Streaming Boot. The OCP Streaming Boot enhancement adds a recovery interface on EP0 so
that a USB **Recovery Agent (host)** can push a firmware image into the device
and have **Caliptra** consume it. OCP "streaming boot" is the
firmware-download use case of the recovery specification.

Two use models share the same device and EP0:

- **Legacy USB.** Standard enumeration and any non-recovery control transfer
  are handled by the legacy USB DMA/register-interface path and serviced by
  device firmware.
- **OCP Streaming Boot.** Recovery-class EP0 control transfers are claimed by
  dedicated hardware (`usb_ocp_recovery_top`) and serviced without
  per-command MCU firmware intervention. Image DWORDs land in an on-chip FIFO
  that Caliptra drains over AXI; Caliptra firmware owns recovery progress and
  the Recovery Agent-visible status.

In the compound Hub design, Streaming Boot is available only on Device 0. The
compound selector values are Hub `0`, Device 0 `1`, and Device 1 `2`. Hub,
Device 1, and non-EP0 traffic continue through the legacy path while Device 0
retains an OCP EP0 claim.

Both use models are simultaneously available once the device is enumerated.
The OCP path can be globally disabled by a safety fallback bit (Section 4).

The device presents a recovery interface with `bInterfaceClass=0xEF`,
`bInterfaceSubClass=0x08`, `bInterfaceProtocol=0x01`, and an OCP Recovery
functional descriptor (type `0x24`, subtype `0x01`,
`bcdOCPRecVersion=0x0110`) advertising `wMaxWrTransferSize` and
`wMaxRdTransferSize`. The OCP v1.1 descriptor is 10 bytes in this field order:
length, type, subtype, reserved byte, maximum write size, maximum read size,
and BCD version. Each OCP command maps to exactly one EP0 control transfer,
classified from the SETUP encoding:
`bmRequestType[6:5]=01` (Class), `[4:0]=00001` (Interface), `bRequest=0x00`
(`OCP_RECOVERY_TRANSFER`), `wValue[7:0]` = OCP command ID, and
`wIndex[7:0]` = recovery interface number.

---

## 2. High-level streaming boot flow

> Refer to companion document:
> [`../CaliptraSSUSBRecoveryDiagram.md`](../CaliptraSSUSBRecoveryDiagram.md)
> for the command-level, actor-oriented protocol flow.

```mermaid
sequenceDiagram
    autonumber
    participant RA as Recovery Agent (USB host)
    participant HW as USB core + OCP streaming boot HW
    participant FW as Device firmware (MCU)
    participant CP as Caliptra core

    Note over FW,HW: A. Core bring-up
    FW->>HW: install descriptors and capability policy
    FW->>HW: init Device 0 mode and EP0, then connect
    Note over RA,HW: B. USB enumeration (legacy path)
    RA->>HW: bus reset + standard enumeration
    HW->>FW: standard EP0 SETUP notification
    FW->>HW: service SET_ADDRESS / SET_CONFIGURATION
    Note over RA,HW: C. Recovery + image push (autonomous OCP HW)
    CP->>HW: publish DEVICE_STATUS / RECOVERY_STATUS
    RA->>HW: read capabilities and poll status
    RA->>HW: write INDIRECT_FIFO_CTRL (CMS, IMAGE_SIZE)
    RA->>HW: stream INDIRECT_FIFO_DATA
    HW-->>CP: payload_available
    Note over HW,CP: D. Consume, verify, and activate (Caliptra firmware)
    RA->>HW: write ACTIVATE_REC_IMG = 0x0F
    CP->>HW: drain INDIRECT_FIFO_DATA over AXI
    CP->>CP: authenticate image
    CP->>CP: perform platform activation or restart
    CP->>HW: publish result and clear ACTIVATE_REC_IMG
    RA->>HW: poll DEVICE_STATUS / RECOVERY_STATUS
```

1. **A - Core bring-up.** Device firmware installs the Recovery descriptor and
   platform capability policy, initializes Device 0 and EP0, and connects the
   device (Section 5).
2. **B - Enumeration (legacy path).** The host resets and enumerates. Standard
   EP0 SETUPs use the legacy endpoint path and are serviced by device firmware
   until the device is configured.
3. **C - Recovery + image push (autonomous).** The host reads Recovery
   capabilities/status and streams the image into the CMS FIFO through
   `INDIRECT_FIFO_DATA`. These OCP-class transfers are claimed and serviced by
   hardware; MCU firmware is not involved per command.
4. **D - Consume, verify, and activate (Caliptra).** Caliptra waits for
   `payload_available`, drains `INDIRECT_FIFO_DATA` over AXI, authenticates the
   image, handles the activation request, performs any platform restart, and
   publishes the result.

---

## 3. Microarchitecture

```mermaid
flowchart TB
    bus["USB 2.0 bus (D+/D-)"]

    subgraph soc["SoC"]
        direction TB
        phy["USB PHY / UTMI (utmi_clk)"]

        subgraph core["Compound USB Core"]
            direction TB
            pie["usb_pie<br/>PIE endpoint engine (utmi_clk)"]
            sync["usb_synchronizer<br/>SIE CDC (utmi to hclk)"]
            select["compound selector<br/>Hub=0, Device0=1, Device1=2"]
            arb["usb_ocp_recovery_post_sync_arb<br/>Device0 SETUP mirror + classify (hclk)"]

            subgraph legacy["Legacy / DMA path"]
                direction TB
                dma["shared usb_dma<br/>physical SETUP + legacy endpoint DMA"]
                regif["usb_reg_if<br/>legacy endpoint IRQ / status"]
                legacy_ahb["legacy usbhsd AHB target<br/>offset 0x000-0x7ff"]
                dma --> regif --> legacy_ahb
            end

            subgraph recovery["Device0 OCP recovery path"]
                direction TB
                a2["A2 ctrl_decode<br/>command legality + word stream"]
                hw_ep["USB hardware endpoint<br/>non-FIFO commands"]
                a4["A4 cms_fifo<br/>sync, 64 DWORD"]
                regblock["generated Recovery register block"]
                a3["A3 rb_adapter<br/>EXT/AHB only"]
                rec_ahb["ahb_slv_sif<br/>Recovery AHB target<br/>offset 0x800-0xfff"]

                a2 --> hw_ep
                a2 --> a4
                hw_ep <--> regblock
                a4 <--> regblock
                regblock <--> a3 <--> rec_ahb
            end

            split["USB local-aperture split"]
            ahb["device AXI-to-AHB bridge"]

            select --> arb
            arb -->|"physical SETUP and legacy traffic"| dma
            arb -->|"claimed SETUP mirror + DATA / STATUS / PING"| a2
            legacy_ahb <--> split
            rec_ahb <--> split
            split <--> ahb
        end

        fab["SoC AXI fabric (dev_axi_aclk)"]
        ahb <--> fab
    end

    bus --> phy --> pie
    pie --> sync --> select
```

The arbiter is inserted after `usb_synchronizer` and before the shared legacy
DMA. Every real Device 0 EP0 SETUP remains on the physical DMA path and is
mirrored into the OCP classifier. Claimed later DATA/STATUS/PING stages use
the Recovery path. USB Recovery Agent commands use direct hardware-interface
or FIFO paths and do not pass through the firmware CPU interface.

The SoC reaches both the legacy controller and Recovery aperture through the
same device AXI-to-AHB bridge. The integration wrapper performs the coarse
`0x000-0x7ff` legacy versus `0x800-0xfff` Recovery selection. The Recovery
AHB slave interface is implemented inside `usb_ocp_recovery_top`.

### 3.1 Clock domains

| Domain | Frequency (MHz) | Blocks |
|---|---|---|
| `utmi_clk` (PHY/PIE) | 60 | USB PHY/UTMI, `usb_pie` protocol engine |
| `hclk == dev_axi_aclk` (SoC) | Min: 60 MHz; max: integration-specific | `usb_synchronizer` hclk side, `usb_ocp_recovery_post_sync_arb`, shared `usb_dma`, `usb_reg_if`, all of `usb_ocp_recovery_top`, and the EXT/AXI bridge |

`usb_synchronizer` is the single USB clock-domain crossing (utmi to hclk). All
OCP Recovery logic runs on the SoC clock, so the active Recovery register and
FIFO surfaces are single-domain and require no additional data-path CDC.

### 3.2 Reset architecture

The Recovery stack receives the USB device subordinate reset as
`dev_axi_aresetn` and uses active-low reset naming throughout.

- **Handwritten Recovery logic.** `usb_ocp_recovery_top`, A2, A3, A4, and the
  post-sync arbiter operate in the `dev_axi_aclk`/hclk domain. A4's FIFO
  storage uses the same reset and has a separate synchronous clear for FIFO
  region reset and USB/Device 0 local reset.
- **Generated register block.** The SystemRDL definition declares `rst_ni` as
  its active-low reset. `usb_ocp_recovery_top` drives the generated block from
  its own `rst_ni`.
- **USB and Device 0 local reset.** USB bus reset, Device 0 port reset, or
  Device 0 disconnect clears retained claim, packet staging, reservations,
  response snapshots, SETUP success-mask tracking, and CMS FIFO contents,
  indices, occupancy, and batch notification. Held disconnect keeps CMS clear.
  `BATCH_ABORTED` history is preserved. The shared compound DMA follows the
  USB controller's reset lifecycle.
- **Assertions.** Handwritten assertion blocks are disabled while their
  active-low reset is asserted.

### 3.3 Post-synchronizer arbiter

`usb_ocp_recovery_post_sync_arb` splices into the hclk side of
`usb_synchronizer`, between the synchronizer and the shared legacy consumers
(`usb_dma`, `usb_reg_if`). It:

- **Forwards and mirrors every Device 0 EP0 SETUP.** The real SETUP request,
  eight data bytes, completion, and notification remain on the physical DMA
  path. The same bytes are captured for OCP classification.
- **Classifies only a successfully completed eight-byte SETUP.** A valid OCP
  envelope retains Device 0 EP0 ownership for later DATA/STATUS/PING. A valid
  non-OCP SETUP remains legacy-owned.
- **Masks only claimed SETUP success publication.** The matching physical DMA
  transaction still receives the real SETUP and performs normal SETUP SRAM,
  `setup_received`, address-update, and toggle effects. Its successful
  completion is withheld from legacy endpoint interrupt/dispatch publication.
- **Routes each later transaction by identity.** Claimed Device 0 EP0
  DATA/STATUS/PING uses the Recovery stack. Hub, Device 1, and non-EP0
  transactions remain legacy-owned even while Device 0 retains a claim.
- **Snapshots response metadata.** Endpoint validity, active/disabled/STALL
  state, toggle, byte count, maximum-packet value, and isochronous/rate
  feedback attributes are captured for the active transaction and held stable
  through wire completion.

#### Arbiter transfer state machine

```mermaid
stateDiagram-v2
    [*] --> T_IDLE

    T_IDLE --> T_MIRROR: Device0 EP0 SETUP request
    T_MIRROR --> T_MIRROR: newer Device0 EP0 SETUP request
    T_META_WAIT --> T_MIRROR: replacement Device0 EP0 SETUP
    T_DATA --> T_MIRROR: replacement Device0 EP0 SETUP
    T_STATUS --> T_MIRROR: replacement Device0 EP0 SETUP
    T_PROT_STALL --> T_MIRROR: replacement Device0 EP0 SETUP

    T_MIRROR --> T_META_WAIT: valid completed OCP SETUP
    T_MIRROR --> T_IDLE: valid completed non-OCP SETUP
    T_MIRROR --> T_IDLE: unsuccessful SETUP, no prior stall
    T_MIRROR --> T_PROT_STALL: unsuccessful replacement SETUP while stalled

    T_META_WAIT --> T_PROT_STALL: decode or SETUP length error
    T_META_WAIT --> T_STATUS: accepted command, wLength = 0
    T_META_WAIT --> T_DATA: accepted command, wLength != 0

    T_DATA --> T_DATA: OUT packet validated and draining
    T_DATA --> T_DATA: IN terminating ZLP still owed
    T_DATA --> T_STATUS: OUT drain complete or IN data complete
    T_DATA --> T_PROT_STALL: protocol or final byte-count error

    T_STATUS --> T_IDLE: successful status stage
    T_STATUS --> T_PROT_STALL: protocol error
    T_PROT_STALL --> T_PROT_STALL: non-SETUP Device0 EP0 request

    note right of T_MIRROR
        SETUP is physical-DMA-owned.
        Recovery mirrors and classifies
        only after successful completion.
    end note

    note right of T_PROT_STALL
        A corrupted or unsuccessful
        replacement SETUP does not
        release the prior stall.
    end note

    note right of T_IDLE
        From every state, hardware reset,
        USB bus reset, Device0 local reset,
        or firmware OCP_CLAIM_ABORT
        returns to T_IDLE.
    end note
```

The transition priority in RTL is:

1. hardware reset, USB bus reset, Device 0 local reset, or firmware claim
   abort returns to `T_IDLE`;
2. a Device 0 EP0 SETUP request enters `T_MIRROR` from any current state;
3. an accepted firmware general-error request enters `T_PROT_STALL` while a
   claim is active;
4. otherwise the current-state transition above applies.

`T_MIRROR` captures the physical SETUP while the shared DMA services it. On
successful completion, a claimed OCP request advances to `T_META_WAIT`; a
normal request returns to `T_IDLE`. `T_META_WAIT` waits for command response
metadata and FIFO admission before exposing DATA-stage behavior. `T_DATA`
owns claimed data transfer, complete-packet validation, and FIFO drain.
`T_STATUS` owns the claimed status stage. `T_PROT_STALL` persistently returns
protocol STALL until a successful replacement SETUP or explicit reset/abort
release.

### 3.4 `usb_ocp_recovery_top` (OCP service stack)

Clocked by `dev_axi_aclk`:

| Block | Role |
|---|---|
| **A2** ctrl_decode | Validates the claimed SETUP command, direction, and length and converts DATA into a word-wide command stream. |
| **USB hardware endpoint** | Services non-FIFO Recovery Agent commands directly from generated register storage/hardware interfaces. Host writes to read-only commands are rejected here as defense in depth. |
| **A3** rb_adapter + register block | A3 converts held EXT/AHB requests into one generated CPU-interface request. It is not used by USB command traffic. |
| **A4** cms_fifo | Owns `INDIRECT_FIFO_*`; a 64-DWORD synchronous FIFO backing store for the image payload, plus indices, full/empty status, and batch notification. |

#### Command legality and protocol STALL

The SETUP transaction itself is ACKed by the USB controller. A claimed command
with an unsupported command, illegal direction, invalid transfer envelope, or
capability-disabled `DEVICE_RESET` enters persistent protocol STALL before
any command side effect.

Fixed-size writes require their exact OCP-defined length.
`INDIRECT_FIFO_DATA` writes accept one through 64 bytes. Fixed-size reads
accept a request from the command's required minimum length through the
advertised 64-byte read envelope and return up to the command-defined response
length, clipped to the host's `wLength`. Invalid OUT/write length uses protocol
error `0x03`; invalid IN framing or length uses `0xFF`.

Protocol-error encodings are:

| Value | Meaning |
|---|---|
| `0x00` | No error |
| `0x01` | Unsupported command or host write to a read-only command |
| `0x02` | Unsupported `RECOVERY_CTRL` or supported `DEVICE_RESET` parameter |
| `0x03` | OUT/write length, FIFO image overrun, or accepted OUT final byte-count error |
| `0x04` | CRC error on DATA of a claimed USB recovery write |
| `0xFF` | Invalid IN framing/length or firmware general error |

Scalar parameter validation uses the same stored capability fields returned
by `PROT_CAP` (OCP Recovery v1.1 Sections 9.1/9.2). CMS bounds are checked for
memory-window image selection; local-image selection requires advertised
local support. Device/management reset, forced recovery and flashless boot
require their respective advertised capabilities. Interface mastering enable
(`0x01`) requires advertised interface isolation; zero remains legal without
that capability for a supported `DEVICE_RESET` command. Reserved scalar
encodings are rejected.

An unsupported scalar parameter commits all three writable bytes before
error `0x02` and persistent STATUS STALL are published. The final OUT-drain
completion pulse cannot cancel this publication; abort retains priority.
There is no rollback or suppression of scalar writes. Firmware still owns
control-action execution policy. A wholly unsupported command instead reports
`0x01` before accepting DATA, with no scalar commitment. This does not add
parameter-error/STALL enforcement for FIFO CMS selectors.

For a claimed recovery write, a failed DATA completion latches `0x04` only
when the packet engine (PIE) reports `ERROR_DATA_CRC` (`0101`). This includes
DATA retransmissions while the write awaits STATUS. The failed attempt is
discarded without a handshake or a payload commit, so normal USB retry
behavior is unchanged. A UTMI `RxError` asserted with `RxActive` and `RxValid`
aborts reception before the CRC16 check and does not itself generate a DATA
CRC error report. SETUP CRC5, other link errors not reported as
`ERROR_DATA_CRC`, control-read STATUS, and non-OCP traffic do not set `0x04`.

`DEVICE_STATUS.PROT_ERROR` retains the first nonzero error selected for
storage; it is not a complete error history or a guarantee of the most
specific diagnosis. Firmware GENERAL injection is independent of USB
error-detection timing; no transaction-wide USB-over-firmware priority is
guaranteed. GENERAL may therefore be reported when USB hardware also detects
a more specific error. Host software must implement handling for all
spec-defined error codes.

USB errors take priority over firmware GENERAL when published to the latch
on the same clock edge. Only a completed Recovery Agent `DEVICE_STATUS` read
clears `PROT_ERROR`; firmware/EXT reads are non-destructive. The clear takes
priority over coincident error sets. These arbitration rules are local
integration policy, not an OCP requirement for arbitration between internal
producers.

**Implementation note:** USB decoder error publication is registered.
Firmware GENERAL can fill an empty latch on the decoder's detection edge,
before that USB error is published. The later USB error does not replace
the first stored error.

### 3.5 CMS image FIFO

The image data path is exposed through `INDIRECT_FIFO_*` and backed by a
synchronous 64-DWORD FIFO. `FIFO_SIZE` and `MAX_TRANSFER_SIZE` both report 64
DWORDs. `WRITE_INDEX` and `READ_INDEX` wrap modulo 64 and are debug fields:
they may be equal at both empty and full, so `FULL` and `EMPTY` are the
authoritative occupancy indicators. All 64 physical entries are usable.

For discovery, `INDIRECT_FIFO_CTRL.CMS` selects the region reported by
`INDIRECT_FIFO_STATUS.REGION_TYPE` (OCP Recovery v1.1 Section 9.2). This
integration reports Code Space for Recovery, Write Only (`000`) when CMS is
below `PROT_CAP.NUM_OF_CMS_REGIONS`, and Unsupported Region (`111`) otherwise.
USB status snapshots and EXT live status use the same decode. Selecting an
unsupported region does not itself introduce a protocol error or STALL;
unsupported-selector write rejection and data isolation are separate work.

The host supplies normal one-to-64-byte OUT transfers. Before accepting a FIFO
DATA packet, the arbiter reserves capacity for the complete packet.
Reservation persists across PING and retry behavior. Insufficient capacity
produces pre-acceptance NAK flow control; at high speed, a successfully
accepted packet that consumes the final reserved capacity may complete with
NYET. Capacity pressure is not an OCP protocol error.

Claimed OUT data is staged in a complete 64-byte packet buffer. The staged
bytes are invisible to the FIFO until the packet:

- completes successfully;
- has the exact expected final byte count; and
- passes link-level validation.

A byte-count mismatch discovered after EOP ACKs the DATA transaction, commits
no FIFO data, sets error `0x03`, and STALLs the following STATUS stage.

For a claimed FIFO write, a failed DATA completion reported by the PIE as
`ERROR_DATA_CRC`, including on a retransmission while the write awaits STATUS,
latches `DEVICE_STATUS.PROT_ERROR = 0x04` if no earlier error is pending.
The failed packet is discarded without a handshake or any FIFO payload
commit, so normal USB retry behavior is unchanged. Other link-invalid DATA
packets are discarded without committing FIFO data or setting an OCP
protocol error.

A validated 64-byte packet drains as 16 consecutive DWORD transfers. STATUS
remains NAK while validation/drain is incomplete. A partial final DWORD uses
byte enables and zero padding. Full DATA acceptance establishes FIFO
commitment. A replacement SETUP preserves the accepted packet and
its drain into CMS. `INDIRECT_FIFO_CTRL.IMAGE_SIZE` is programmed and reported
in DWORD units; byte-exact final image length, if required, comes from the
image format or a higher-level firmware contract.

`payload_available` asserts when the FIFO reaches 64 DWORDs, or when a
nonempty terminal image batch completes, and remains asserted until the FIFO
is empty. Caliptra waits for this level before reading
`INDIRECT_FIFO_DATA`; each accepted EXT read pops exactly one DWORD.

The published-batch contract requires every otherwise legal later
`INDIRECT_FIFO_DATA` OUT request to receive NAK while `payload_available`
remains asserted, including after Caliptra has partially drained the batch
and physical FIFO space has reopened. Caliptra drains each published batch
completely, up to 256 bytes,
and host software waits for FIFO empty and `payload_available` deassertion
before submitting the next batch. The post-sync arbiter input
`fifo_payload_available_i` is the dedicated admission interlock for this
policy. FIFO free-space admission and packet reservation are both gated by
this published-batch interlock, so partial drain cannot reopen host admission.

This design advertises the minimum single-packet transfer size,
`wMaxRdTransferSize = wMaxWrTransferSize = 64`. Each OCP DATA stage fits in
one 64-byte MaxPacket; large images are streamed as many
`INDIRECT_FIFO_DATA` transfers.

### 3.6 EXT / AXI register + drain path

Caliptra reaches the OCP register aperture as an AXI master: SoC AXI fabric to
the device AXI-to-AHB bridge and then the package-defined Recovery portion of
the local USB device aperture. For the current 4 KiB local USB window:

- `0x000-0x7ff` remains the legacy `usbhsd` register aperture.
- `0x800-0xfff` is the Recovery aperture. The integration wrapper
  range-checks the address and subtracts the Recovery base.

Integrators must ensure that all EXT accesses to the Recovery aperture use
DWORD-aligned 32-bit transactions.
The device AXI-to-AHB bridge forwards AXI address and transfer size without
adding alignment enforcement. `usb_ocp_recovery_top` contains `ahb_slv_sif`,
which captures the selected AHB transaction and holds it until the internal
owner responds. A3 (`usb_ocp_recovery_rb_adapter`) converts that held EXT
request into one generated CPU-interface request and forces CPUif address bits
`[1:0]` to zero. Unaligned addresses are coerced to the containing DWORD for
CPUif decode, but are unsupported and trigger a simulation assertion.
Address normalization does not relax the integrator alignment requirement.
Software side effects occur exactly once.

Each EXT `INDIRECT_FIFO_STATUS_0` through `INDIRECT_FIFO_STATUS_4` read
returns the live value for that individual access. Firmware treats separate
status reads as independent samples, not an atomic multiword snapshot.
The USB `INDIRECT_FIFO_STATUS` command retains its own coherent response
snapshot; EXT reads do not capture or retain one. USB word0 always uses live
status and refreshes the snapshot for later words, even if an earlier read was
interrupted and the CMS selector changed without RESET.

`DEVICE_STATUS_1.HEARTBEAT` stores firmware EXT writes and supplies USB
`DEVICE_STATUS` bytes 4-5. The USB command remains read-only. Firmware owns
counter progression and advertised timing; this field adds no autonomous
heartbeat counter.

Non-32-bit EXT reads and writes are unsupported. `ahb_slv_sif` can present byte or
halfword data, but the adapter drives all CPUif write bit-enables, so sub-word
writes can overwrite other fields in the addressed DWORD. The integrator must
prevent such accesses.

USB non-FIFO commands use the direct hardware endpoint. USB FIFO commands use
A4 directly. New EXT requests are admitted when no USB command is requesting
the resource. Once an EXT transfer is admitted, it remains in flight until
acknowledgement.

Every EXT FIFO control, status, and data access is deferred while a claimed
USB FIFO command or packet reservation owns the FIFO aperture, and at the
reset-entry flush boundary. During held USB bus reset or Device 0 disconnect,
FIFO control/status accesses resume after that boundary. EXT
`INDIRECT_FIFO_DATA` reads additionally wait for `payload_available`.

### 3.7 Firmware-owned recovery procedure

Caliptra firmware owns `DEVICE_STATUS.DEV_STATUS`, `DEVICE_STATUS.REC_REASON_CODE`,
`RECOVERY_STATUS`, and firmware-programmable hardware status through the EXT
CPU interface. The USB Recovery Agent reads those stored values but cannot
write host-read-only fields.

`RECOVERY_CTRL.ACTIVATE_REC_IMG` is a request field. The Recovery Agent writes
`0x0F`; `recovery_image_activated` reflects that stored value. Caliptra
firmware drains and verifies the image, performs any platform activation or
restart, publishes the result, and clears the request.

`DEVICE_STATUS.PROT_ERROR` is a sticky hardware latch. A completed Recovery
Agent `DEVICE_STATUS` read returns and clears it; firmware reads are
non-destructive.

A replacement SETUP cancels an incomplete FIFO DATA command,
discards its unaccepted packet staging, releases its reservation, and sets
`CALIPTRA_STATUS.BATCH_ABORTED`. Fully accepted DATA continues draining into
CMS as described in Section 3.5.

`CALIPTRA_CTRL.OCP_CLAIM_ABORT` is a firmware-only write-one request that
releases the retained claim and protocol STALL, clears packet staging and
reservation, and then self-clears. It takes priority over packet acceptance
and drain. Canceling an incomplete FIFO command or a pending accepted-packet
drain sets `BATCH_ABORTED`; DWORDs already published to CMS remain committed.

`BATCH_ABORTED` is sticky cancellation history, not a prerequisite for firmware
`OCP_PROTOCOL_ERROR_GENERAL` (`0xFF`). Hardware accepts a request only when no
FIFO DATA reservation is active, protecting capture and accepted-payload drain.
An accepted request fills an empty `DEVICE_STATUS.PROT_ERROR` latch subject to
Section 3.4 arbitration. If a Device 0 OCP claim remains active, the arbiter also
enters persistent protocol STALL. The stored request self-clears even when
blocked; firmware must issue a new request later rather than expect replay.
Successful register access and request-bit self-clear do not acknowledge
hardware admission or guarantee that GENERAL was recorded. Software should read
from the DEVICE_STATUS register to confirm that the requested protocol error was
latched.

`INDIRECT_FIFO_CTRL.RESET` atomically clears FIFO state and `BATCH_ABORTED`,
sets `CALIPTRA_STATUS.REGION_RESET`, and self-clears for subsequent readback.
`REGION_RESET` records explicit FIFO resets and is firmware write-one-clear.
A new FIFO reset event wins a simultaneous `REGION_RESET` clear.

---

## 4. Path enablement - legacy and OCP coexisting

Both paths are always structurally present; the arbiter routes per
transaction:

- **Legacy path is never removed.** Standard enumeration and every
  non-recovery EP0 transfer use the physical legacy DMA/register path.
- **Physical SETUP delivery is always retained.** Every real Device 0 EP0
  SETUP reaches the shared DMA. Recovery mirrors the bytes for classification.
  If claimed, only the matching successful SETUP interrupt/dispatch
  publication is masked.
- **OCP path is active by default.** Once the Recovery interface is advertised
  and the device is enumerated, valid Recovery-class SETUPs are claimed
  automatically. There is no per-transfer firmware enable step.
- **Compound isolation.** Only Device 0 is claimable. Hub, Device 1, and
  non-EP0 transactions remain legacy-owned during Device 0 claim, drain,
  STATUS wait, or protocol STALL.
- **Global override (chicken bit).** `CALIPTRA_CTRL.OCP_PATH_DISABLE` is an
  EXT/firmware-only field that prevents new OCP claims. With it set, Device 0
  EP0 traffic remains on the legacy path. Reset default `0` means Recovery
  classification is active.

---

## 5. Required initialization before OCP Streaming Boot

OCP Streaming Boot is serviceable only after the USB device controller is initialized
and Device 0 is enumerated and configured. Device-controller bring-up and
enumeration are MCU firmware responsibilities, following the general USB2
device programming flow in the
[USB2 Programmer's Guide](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md).
That guide is authoritative for generic controller bring-up; this document
calls out the streaming-boot-specific requirements:

- **Advertise the Recovery interface.** Install the OCP Recovery
  configuration/interface/functional descriptors before connecting Device 0,
  so the host discovers the interface during enumeration. Validation OCP v1.1
  firmware supplies this descriptor through the shared
  `usb_get_config_descriptor()` hook implemented in `usb_ocp_recovery.c`.
- **Apply platform capability policy before connection.** The current platform
  clears Forced Recovery, Management Reset, Device Reset, Interface Isolation,
  and Flashless Boot. The resulting runtime `AGENT_CAPS` value is `0x1691`.
  This still advertises Push C-image without its required INDIRECT_CTRL
  dependency (OCP Recovery v1.1 Section 9.2). Shared validation reports that
  known compliance finding as a warning; other capability violations remain
  errors.
- **Keep legacy dispatch notification-qualified.** Hardware services claimed
  OCP commands without MCU class-hook dispatch. A notified unsupported legacy
  class request follows normal current-request STALL preparation; an
  OCP-shaped request can legitimately use that path when Recovery is disabled.

`DEVICE_RESET` command support follows the live reset-related capability
fields. With all five unsupported platform capabilities cleared, the command
is rejected as unsupported. If firmware later advertises any of those
capabilities, the implemented command accepts reads requesting the advertised
`wMaxRdTransferSize` (OCP Recovery v1.1 Section 8.5.1) and exact 3-byte writes.

Only after Device 0 is configured are Recovery-class control transfers
serviceable. The OCP path itself needs no separate enable and remains active
while `OCP_PATH_DISABLE` is clear.

---

## 6. Caliptra interaction (production)

Caliptra is the streaming boot image consumer (the OCP "Device Firmware" role). As
an AXI master it interacts with the OCP Recovery register aperture:

1. **Publish status.** Program the firmware-owned `DEVICE_STATUS`,
   `RECOVERY_STATUS`, and hardware-status fields used by the Recovery Agent.
2. **Detect a batch.** Wait for
   `cptra_ss_usb_recovery_payload_available_o`; then read
   `INDIRECT_FIFO_CTRL.IMAGE_SIZE` in DWORD units and inspect
   `INDIRECT_FIFO_STATUS`.
3. **Drain.** Read `INDIRECT_FIFO_DATA` repeatedly until the notified batch is
   empty. Each accepted read pops one DWORD from the CMS FIFO.
4. **Authenticate.** Verify the image through Caliptra's normal secure-boot or
   authentication path.
5. **Handle activation.** Observe `ACTIVATE_REC_IMG == 0x0F`, perform the
   platform activation/restart required by firmware policy, publish success or
   failure, and clear the request.
6. **Handle interrupted batches.** If `BATCH_ABORTED` is set, reconcile retained
   FIFO data and image progress and, when appropriate, request
   firmware-originated general protocol error `0xFF`. Such requests are also
   available without abort history, subject to FIFO-reservation protection.

OCP commands used on this path include `DEVICE_STATUS`,
`INDIRECT_FIFO_CTRL`, `INDIRECT_FIFO_STATUS`, `INDIRECT_FIFO_DATA`,
`RECOVERY_CTRL`, and `RECOVERY_STATUS`.

> Register bit-behavior scope: the per-command behavior defined by OCP
> (clear-on-read, RW, RO) is the contract between the Recovery Agent and the
> device. It is not necessarily the contract for internal firmware EXT/AXI
> accesses. For example, `DEVICE_STATUS.PROT_ERROR` clear-on-read applies to a
> completed Recovery Agent read, not a Caliptra read.

---

## 7. Register aperture

The Recovery register aperture is placed at offset `0x800` within the local USB
register space; legacy `usbhsd` registers occupy `0x000-0x7ff`, and Recovery
occupies `0x800-0xfff`.

The generated field descriptions, offsets, access types, and reset values are
published in the
[Caliptra Subsystem Register Reference](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=).
The maintained source is:

`third_party/usb2/systemrdl/usb_ocp_recovery_reg.rdl`

The aperture includes the OCP commands `PROT_CAP`, `DEVICE_ID`,
`DEVICE_STATUS`, `DEVICE_RESET`, `RECOVERY_CTRL`, `RECOVERY_STATUS`,
`HW_STATUS`, `INDIRECT_FIFO_CTRL`, `INDIRECT_FIFO_STATUS`,
`INDIRECT_FIFO_DATA`, and `VENDOR`, plus Caliptra-specific
`CALIPTRA_CTRL`, `CALIPTRA_STATUS`, and `CALIPTRA_SETUP_DEBUG`.

### 7.1 Diagnostic SETUP and arbiter visibility

These Caliptra-only words are outside the USB command set and in the same clock
domain as the post-sync arbiter. Reads are non-destructive.
`CALIPTRA_STATUS.REGION_RESET` is write-one-clear; the remaining fields and
`CALIPTRA_SETUP_DEBUG` are read-only.
Offsets below are relative to the Recovery aperture (add `0x800` for the
shared Combo-local address). Use generated register/field symbols in software.

| Register | Recovery offset | Fields |
|---|---|---|
| `CALIPTRA_STATUS` | `0x204` | `REGION_RESET[0]` (W1C); FIFO status `[3:1]`; live `POST_SYNC_ARB_STATE[6:4]`; `[31:7]` zero |
| `CALIPTRA_SETUP_DEBUG` | `0x208` | `GENERATION[11:0]`; `OWNER_OCP[12]`; `[31:13]` zero |

`GENERATION` advances modulo 4096 once per accepted complete, successful,
eight-byte Device0 EP0 SETUP, for both legacy and OCP owners. Accepted retries
count separately, including valid requests whose command later STALLs.
Bad-CRC, incomplete, wrong-length, DATA, and STATUS packets do not advance it.
`OWNER_OCP` updates atomically with the generation: one for the current accepted
OCP classification, zero for legacy (including the path-disabled fallback),
not the previous retained owner. Both reset to zero on global reset, USB bus
reset, Device0 port reset, or Device0 disconnect; reset wins acceptance.
Claim abort, protocol error, path-disable writes, and unrelated Hub/Device1
activity do not by themselves reset the word.

`POST_SYNC_ARB_STATE` reports registered state with explicit encoding:
0 IDLE, 1 MIRROR, 2 META_WAIT, 3 DATA, 4 STATUS, 5 PROT_STALL; 6-7 are reserved.
It follows the real FSM's reset/transition behavior without separate retention.
The live state and last-accepted-SETUP word are not an atomic cross-register
snapshot. Neither certifies SETUP SRAM validity/coherency or firmware readiness;
the mirror write drain may finish later. Neither changes notification timing
or authorizes firmware dispatch.

---

## 8. Key invariants

- **Single-packet OCP DATA.** Advertised
  `wMaxRdTransferSize = wMaxWrTransferSize = 64`, so each OCP DATA stage is at
  most one 64-byte MaxPacket.
- **Physical SETUP preservation.** Every real Device 0 EP0 SETUP reaches the
  shared physical DMA. Recovery classification never fabricates or replays a
  SETUP.
- **Selective success masking.** A claimed SETUP retains physical SETUP side
  effects but suppresses only the matching legacy successful-completion
  interrupt/dispatch publication.
- **Compound transparency.** Hub, Device 1, and non-EP0 traffic remain
  independently serviceable during all retained Device 0 OCP states.
- **Transaction-stable responses.** Response metadata is snapped for the
  active transaction and cannot change before wire completion.
- **Persistent protocol STALL.** A protocol error remains stalled until a
  successfully completed replacement SETUP, bus reset, Device 0 local reset,
  or firmware claim abort. A corrupt replacement SETUP does not release it.
- **Packet and batch integrity.** A USB OUT packet is committed only after
  complete-packet validation. A superseding SETUP cancels an incomplete FIFO
  write and sets `BATCH_ABORTED`, while accepted DATA and CMS contents are
  preserved. Firmware claim abort discards the remaining RX drain and
  preserves DWORDs already published to CMS.
- **FIFO occupancy.** All 64 entries are usable. Equal indices are legal at
  empty and full; `EMPTY` and `FULL` are authoritative.
- **Reservation before acceptance.** PING/DATA acceptance implies capacity is
  reserved for the whole packet. Capacity pressure NAK/NYET is flow control,
  not protocol error.
- **Published-batch isolation.** While `payload_available` is asserted, an
  otherwise legal FIFO DATA request receives NAK until the FIFO becomes empty and
  `payload_available` deasserts. Partial firmware drain does not reopen host
  admission.
- **Bounded drain.** A valid 64-byte packet drains as 16 consecutive accepted
  DWORDs while STATUS remains NAK.
- **Local teardown.** USB bus reset and Device 0 disconnect/reset clear
  Recovery-local state and CMS while preserving `BATCH_ABORTED` history.

---

## 9. Companion documentation

- Protocol-flow companion:
  [`../CaliptraSSUSBRecoveryDiagram.md`](../CaliptraSSUSBRecoveryDiagram.md)
- Generated register reference:
  [Caliptra Subsystem Register Reference](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=)

---

## 10. Implemented mirrored-SETUP firmware contract

The implementation forwards every real Device 0 EP0 SETUP request/data/
completion to the shared legacy DMA while observing the same eight-byte
payload for OCP classification. A claimed SETUP may overwrite the legacy
SETUP SRAM and produces the normal valid `setup_received` effects. Hardware
suppresses only the claimed SETUP's matching successful DMA interrupt/
dispatch publication. Subsequent DATA/STATUS/PING transactions remain
OCP-owned; Hub, Device 1, and non-EP0 transactions remain legacy-owned.

### 10.1 Supersession and firmware responsibility

A replacement SETUP supersedes the preceding EP0 operation (USB 2.0 Section
5.5.5). Obsolete requests are not queued for later firmware execution.
Production MCU firmware must:

1. Discover new legacy SETUP work only from its corresponding EP0 OUT
   new-transfer interrupt/ISR-mailbox notification, not by polling
   `DEVCMDSTAT.SETUP`. Preserve events during ISR handoff and
   distinguish DATA/STATUS completion and old sticky IRQs.
   If SETUP is observed without that notification, leave it set: do not
   dispatch, clear it, or rearm descriptors solely because its level is one.
   A subsequent legacy SETUP supplies the normal service opportunity.
2. Prepare the current request's payload and BOTH EP0 OUT/IN descriptors:
   buffer addresses, byte counts, ACTIVE, and STALL for the current
   DATA/STATUS phases. Set unused directions intentionally inactive/stalled
   as appropriate. Preserve the SETUP pointer at ECL offset `0x04`; OUT and IN
   descriptors are at `0x00` and `0x08`.
3. Complete and order all preparation before the FIRST SETUP-clearing
   `DEVCMDSTAT` write, including helper RMWs that echo the W1C SETUP bit.
   A final explicit `usb_clear_setup_bit()` is not a unique release operation.
   Preserve the owning controller's staged address shadow on every such RMW;
   reads return the live address, not the staged value.
4. Keep response preparation/release within protocol and host retry timing
   budgets; defer logging, sleeps, and slow operations until afterwards.

The legacy DMA NAK-gates DATA/STATUS while SETUP is pending, while SETUP
acceptance remains available. Recovery-owned responses bypass legacy
descriptors. Each later legacy SETUP reasserts that gate: current payload
and both-direction preparation replace the preceding response before release,
so retained SRAM contents cannot supply the compliant current response.

The MCU legacy dispatcher and Caliptra Recovery library are separate flows.
Suppressing a claimed SETUP's successful legacy interrupt does not prevent
Recovery service.

`DEVCMDSTAT.SETUP` is a sticky pending bit, not a counter or generation
number. If it is already one, another SETUP leaves it one. Forwarding
`setup_received` does not by itself detect every replacement, make two SRAM
word reads atomic, or cancel an already-executing handler. No atomic hardware
cancellation guarantee is implied.

### 10.2 Hardware boundaries and timing obligations

The implemented hardware boundaries are:

- OCP captures and validates its own SETUP copy, maintains its own control
  toggles, and isolates claimed DATA/STATUS/PING and NAK reporting from legacy
  DMA.
- Forwarding valid `setup_received` preserves the existing software flag,
  address update, SETUP SRAM, and legacy toggle effects. The local DMA success
  mask does not change the real PIE result.
- The success mask is qualified by the Device 0 SETUP transaction owner and
  retained until the matching DMA valid lifecycle retires. A raw next
  `epinfo_req` is not treated as proof of DMA retirement.
- USB bus reset and Device 0 local reset clear mask/tracking unconditionally,
  without requiring normal DMA retirement.
- Non-EP0, Hub, and Device 1 responses, success, and interrupts are selected
  by current transaction identity and are not suppressed by retained Device 0
  EP0 claim or stall state.
- Late legacy response preparation cannot drive the wire while Recovery owns
  Device 0 EP0. The next legacy SETUP gate and both-direction current-request
  preparation govern subsequent legacy service as specified in Section 10.1.
- Response metadata remains transaction-stable. Late register or error changes
  affect a later request, not the transaction already on the wire.
- FIFO packet capacity is reserved before ACK/PING acceptance, and an accepted
  FIFO packet cannot later fail because firmware consumed or changed capacity.

### 10.3 Relationship to Caliptra firmware and error recovery

Notification-qualified legacy EP0 service concerns MCU device firmware,
not per-command service of OCP Streaming Boot. Caliptra's FIFO drain and
firmware-owned Recovery status obligations in Sections 3.7 and 6 remain.

`INDIRECT_FIFO_DATA` commitment follows successful full-DATA acceptance.
Replacement SETUP preserves accepted DATA while canceling incomplete writes.
Firmware `OCP_CLAIM_ABORT` purges pending RX, including an accepted packet's
remaining drain, while preserving DWORDs already published to CMS.
Command/drain cancellation latches `BATCH_ABORTED` as described in Section 3.7.
USB bus reset and Device 0 disconnect/reset clear CMS and Recovery-local
state as described in Section 3.2.

Firmware may request general error `0xFF`.
Hardware accepts only without an active FIFO DATA reservation and self-clears
the request even when blocked, with no deferred replay. Accepted requests
record `PROT_ERROR=0xFF` only when the latch is empty and no same-edge clear or
USB publication wins (Section 3.4). If a Device 0 OCP claim remains active, the
arbiter also holds Device 0 EP0 in persistent protocol STALL.
A completed Recovery Agent `DEVICE_STATUS` read
returns and clears the error.

**Reconnect requirement:** the host performs a USB bus reset after Device 0
reconnection and before new endpoint traffic. That reset flushes shared DMA
state. Recovery-local claim, staging, reservation, success-mask, response
tracking, and CMS are cleared at the local reset boundary.

### 10.4 Verification boundaries

`caliptra_ss_usb_ocp_setup_supersession` checks all eight legacy/OCP owner-pair
and DATA/STATUS-pending combinations, plus an identical accepted SETUP reissue
for each owner, using VIP packet observations. Reissues are accepted SETUP
occurrences, not lost-ACK injection. Each occurrence requires its own ordered
transfer ending; identical headers cannot reuse an earlier completion.
The scoreboard checks externally visible request stages, response bytes,
notification-qualified legacy service, held legacy NAKs, release-to-response
timing, and replacement completion. Firmware command/status messages
coordinate the responder; they are not proof of DUT correctness. The shared
legacy EP0 observer remains available to other tests without a reduced API.

Three tests separate the additional responsibilities:

| Test suffix (`caliptra_ss_usb_ocp_`) | Responsibility |
|---|---|
| `setup_malformed` | Four one-attempt short/bad-CRC injections using legacy and runtime-discovered OCP-looking bytes, each followed by valid recovery |
| `setup_stale_negative` | Deliberate premature-clear exposure and fresh service |
| `setup_debug_csr` | AXI generation/owner and reserved/RO checks in retained DATA/STATUS and observed-STALL windows; runtime FIFO empty/partial/full/drained and payload preservation |

Malformed stimulus relies on documented VIP exceptions, actual-transfer
binding and transmission completion. This is not a claim of independently
captured DUT-received bytes. Any expected bad-CRC no-response report is scoped
to that one transfer and reporting interval; unrelated errors remain errors.

Implementation covergroups in
`src/usb/coverage/usb_cov_if.sv` record internal
states, replacement context and SETUP-completion disposition locally. They
export no interface to the scoreboard or sequence. Coverage hits establish
exercise, not internal correctness; missing bins remain coverage-closure work.
The `usb_coverage` build dependency supplies an `FCOV`-gated `usb_cov_bind`
that attaches to the shared USB wrapper in both subsystem and standalone USB
testbenches. The subsystem instantiates the bind through its TB services.
Internal SETUP forwarding, DMA/IRQ behavior and SRAM mirroring require their
own implementation verification and are not inferred from a passing USB test.

Additional standalone coverage is tracked separately:

| Test suffix (`caliptra_ss_usb_ocp_`) | Scope and current evidence |
|---|---|
| `setup_debug_wrap` | Passing 4100-accepted-SETUP campaign crosses modulo-4096 rollover through real legacy/OCP traffic, with complete DATA/STATUS service and AXI checkpoints; no forced counter |
| `setup_address_handoff` | Passing Address-state campaign uses real deconfiguration, completed and interrupted nonzero SET_ADDRESS, actual token destinations, old-address STATUS, full 2ms address recovery and Configured-state legacy/OCP interleaving |

**`setup_termination`**

- **Design:** Supersede a legacy EP0 transfer with a claimed OCP SETUP, then
  apply bus reset, MCU-initiated disconnect, OCP path disable, or claim abort
  with DATA or STATUS pending. Check ownership and cleanup for each cause
  and verify fresh legacy and OCP service. Disconnect recovery requires
  confirmed host detach, reattach, and re-enumeration.
- **Working:** All eight cases are implemented. Both reset cases pass,
  including re-enumeration and fresh service. The DATA-pending disconnect
  verifies `DCON=0` by AXI readback, cleared diagnostics, an idle arbiter,
  and no escaped DATA or STATUS before PHY assistance.
- **Blocker:** The local VIP PHY dequeues `DETACH_DEVICE` but does not
  complete it before the watchdog expires. The test stops before confirmed
  host detach, reconnect, or the remaining cases.

**`setup_incomplete_packet`**

- **Design:** Abort an in-flight SETUP `DATA0` with legacy-looking and
  OCP-looking headers. Verify how the packet ends at the DUT, that the
  incomplete SETUP is not accepted and does not change ownership, and that
  fresh valid requests succeed.
- **Working:** The active abort and protocol transfer retirement work for
  the legacy-looking case. DUT-facing waveforms show the PID and two payload
  bytes but not the original tail or CRC.
- **Blocker:** UTMI `RXActive` and `RXValid` stay asserted, and PHY descriptor
  retirement is unconfirmed. The test skips the OCP-looking case and valid
  recovery, so missing-EOP coverage remains unqualified.

Both blocked tests can be run manually using their standalone definitions
but are excluded from regressions.

Combined Hub/Device1 traffic isolation belongs to the hub-enablement
workstream. The integration test-plan CSV records results and remaining gaps.

---

## 11. Caliptra-specific requirements

Caliptra transfers a streaming-boot image through a FIFO shared by the USB
interface and Caliptra firmware. Host writes place image data in the FIFO;
the `payload_available` signal tells firmware when a batch is ready to read.
Firmware reads the complete batch before the USB interface accepts the next
batch. This arrangement supports the existing firmware consumption model
used for both USB and I3C streaming boot.

Host software should use 64-byte writes to fill each 256-byte batch, with a
shorter write permitted at the end of the image. Firmware is notified when
the FIFO is full or the final image data has arrived. For example, 252 bytes
of an image that still has more data to transfer do not trigger notification.
A PING request cannot force FIFO draining: `payload_available` depends on
FIFO occupancy and progress toward the programmed image size, not on host
readiness queries. Host software must therefore finish each batch rather
than wait for firmware to consume an incomplete, nonfinal batch.

The two specification deviations below support this batching model and the
existing firmware interface. They describe Caliptra-specific behavior that
host software must account for.

### 11.1 USB-OCP-FIFO-001: Full-capacity FIFO with equal indices

**Specification requirement.** OCP Recovery v1.1 Section 8.2.5 requires a
NACK for a transfer that would advance WRITE_INDEX to equal READ_INDEX.
These indices identify the next FIFO locations to write and read. Reserving
one unused entry allows software to interpret equal indices as an empty FIFO.

**Example.** With a 64-DWORD FIFO, READ_INDEX=0 and WRITE_INDEX=48, accepting
another 16 DWORDs wraps WRITE_INDEX to zero. Under the specification, that
transfer must receive NACK rather than make the indices equal.

**Caliptra behavior and rationale.** Caliptra accepts the transfer, using
all 64 DWORD entries to hold a complete 256-byte batch. The FULL and EMPTY
flags distinguish a full FIFO from an empty one even when the indices are
equal. This is backwards compatible with the I3C implementation in Caliptra,
to support host software portability. Requests that do not fit receive NAK
without adding data to the FIFO. Accepting the transfer that makes the
indices equal is the approved deviation USB-OCP-FIFO-001.

**Integration and host requirements.** Use FULL and EMPTY to distinguish
equal-index states; the specification's reserved-entry calculation does not
describe Caliptra's usable capacity. The device checks available capacity
before accepting writes. Once `payload_available` is asserted, new FIFO data
is blocked until firmware has read the entire batch, even if some space
becomes free while firmware is reading.

**Verification coverage.** The testcase
`caliptra_ss_usb_ocp_fifo_local_behavior` exercises this behavior.
LOCAL1 fills the advertised capacity and checks NYET/FULL/equal indices;
LOCAL2 and LOCAL3 check full-FIFO NAK, byte-exact drain and same-request retry.
`caliptra_ss_usb_ocp_fifo_ring` (`OCP_FIFO_014_RING_BOUNDARY_ROLLOVER`),
`caliptra_ss_usb_ocp_fifo_flow_indices` (`OCP_FIFO_011_FLOW_CTRL_INDICES`) and
`caliptra_ss_usb_ocp_fifo_flow_status_flags` (`OCP_FIFO_012_FLOW_CTRL_STATUS_FLAGS`)
tests also exercise full-capacity/equal-index acceptance. These checks validate
Caliptra's documented behavior rather than enforcing the spec reserved-entry
calculation.

### 11.2 USB-PING-001: Request-qualified near-full PING ACK

**Specification requirement.** A USB host uses PING to ask whether an
endpoint can accept OUT data. USB 2.0 Section 8.5.1 requires an ACK response
only when there is space for the endpoint's maximum packet size
(`wMaxPacketSize`), which is 64 bytes for high-speed control endpoint EP0.
This requirement applies even when the pending control write is shorter.
The OCP descriptor's `wMaxWrTransferSize` separately limits the size of an
OCP write; both limits are 64 bytes in Caliptra's current configuration.

**Example.** Program a 256-byte image and commit 252 bytes, leaving four
FIFO bytes and four image bytes remaining. After an accepted
`INDIRECT_FIFO_DATA` SETUP with `wLength=4`, issue PING before OUT DATA.
The specification requires NAK because less than one maximum packet fits.

**Caliptra behavior and rationale.** For an OCP FIFO write, Caliptra uses
the length supplied in the preceding SETUP request (`wLength`) to determine
whether the write fits. It uses that same decision when responding to PING.
In this example, it can return ACK because the requested four bytes fit and
firmware has not yet been notified to drain the FIFO. This request-sized
readiness decision, rather than a maximum-packet readiness decision, is the
deviation USB-PING-001.

The SETUP request identifies the OCP command and write length before its
data stage begins. Because supported writes fit in one control DATA packet,
a host that sends the declared amount can complete this four-byte write
without overflowing the FIFO. It completes the final image batch in the
example above. Keeping the existing request-sized readiness decision avoids
changing the shared USB packet engine and non-OCP transfer handling.

**Integration and host requirements.** A PING ACK does not authorize the
host to exceed the write length declared in SETUP. Host software must honor
that length and should use the 64-byte batching pattern described above.
The device must still check the request against both physical free space
and remaining image size; a non-full FIFO alone is not sufficient for ACK.
If the declared write length, rounded up to DWORDs, exceeds the image
remainder, the device STALLs at the DATA stage and latches `0x03`.
This also applies before a nonzero image size is programmed and after the
image is complete. STALL takes priority over capacity NAK; a new SETUP
clears the protocol STALL, not the latched error.
The device also blocks otherwise legal writes while firmware drains a notified
batch and reserves space for an admitted write. These protections are essential
to the rationale for this deviation. The deviation applies to claimed OCP transfers and must
be reassessed if writes spanning multiple DATA packets are introduced.

**Verification coverage.** LOCAL4 of
`caliptra_ss_usb_ocp_fifo_local_behavior` checks the strict USB maximum-packet
requirement. Enable it with `+USB_OCP_CHECK_NEAR_FULL_PING`. Caliptra's ACK in
the example produces a test error and an independent FIFO-model rejection,
preserving visibility of the specification deviation rather than reporting
a compliance pass.

Without that plusarg, LOCAL4 is omitted and an `OCP_LOCAL_WAIVER` message
identifies the waiver.
The remaining scenarios stay enabled, including direct short-write acceptance
(LOCAL5) and PING readiness after firmware has drained a complete batch
(LOCAL3).
