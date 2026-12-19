<div align="center">
  <img src="./images/OCP_logo.png" alt="OCP Logo">
</div>

<h1 align="center"> Caliptra Subsystem Hardware Specification </h1>
<h3 align="center"> Version 2.2.0 </h3>

- [Scope](#scope)
  - [Document Version](#document-version)
- [Caliptra Subsystem Requirements](#caliptra-subsystem-requirements)
  - [Definitions](#definitions)
  - [Caliptra-Passive-Mode (Legacy)](#caliptra-passive-mode-legacy)
  - [Caliptra-subsystem-mode](#caliptra-subsystem-mode)
  - [Caliptra Subsystem Architectural Requirements](#caliptra-subsystem-architectural-requirements)
  - [Caliptra Subsystem HW Requirements](#caliptra-subsystem-hw-requirements)
    - [Caliptra 2.0/2.1 HW requirements (Subsystem Support)](#caliptra-2021-hw-requirements-subsystem-support)
    - [Caliptra 2.2 HW requirements (Subsystem Support)](#caliptra-22-hw-requirements-subsystem-support)
    - [Caliptra 2.0/2.1 HW requirements (Not subsystem related)](#caliptra-2021-hw-requirements-not-subsystem-related)
    - [Caliptra Potential Future HW Features](#caliptra-potential-future-hw-features)
    - [MCU HW requirements](#mcu-hw-requirements)
    - [Caliptra 2.0/2.1 Subsystem Components HW requirements](#caliptra-2021-subsystem-components-hw-requirements)
      - [Fabric](#fabric)
      - [MCU SRAM](#mcu-sram)
      - [MCU ROM](#mcu-rom)
      - [I3C](#i3c)
      - [Fuse Controller](#fuse-controller)
      - [MCI](#mci)
    - [Caliptra 2.2 Subsystem Components HW requirements](#caliptra-22-subsystem-components-hw-requirements)
      - [USB](#usb)
  - [Caliptra Subsystem Hardware Block Diagram](#caliptra-subsystem-hardware-block-diagram)
- [Caliptra Subsystem Architectural Flows](#caliptra-subsystem-architectural-flows)
  - [USB Streaming Boot (Caliptra SS 2.2)](#usb-streaming-boot)
  - [I3C Streaming Boot (Recovery) Interface](#i3c-streaming-boot-recovery-interface)
    - [Streaming Boot (Recovery) Interface hard coded logic](#streaming-boot-recovery-interface-hard-coded-logic)
    - [Hardware Registers](#hardware-registers)
    - [Streaming Boot (Recovery) Interface Wires](#streaming-boot-recovery-interface-wires)
    - [I3C Streaming Boot (Recovery) Flow](#i3c-streaming-boot-recovery-flow)
    - [Caliptra ROM Requirements for OCP Streaming Boot](#caliptra-rom-requirements-for-ocp-streaming-boot)
    - [I3C and Caliptra-AXI Interactions](#i3c-and-caliptra-axi-interactions)
  - [AXI Streaming Boot (Recovery) Interface](#axi-streaming-boot-recovery-interface)
    - [AXI Streaming Boot Flow implementation](#axi-streaming-boot-flow-implementation)
    - [AXI Streaming Boot Handler](#axi-streaming-boot-handler)
    - [AXI Streaming Boot CSRs](#axi-streaming-boot-csrs)
- [Caliptra Core AXI Manager \& DMA assist](#caliptra-core-axi-manager--dma-assist)
  - [AXI Feature Support](#axi-feature-support)
  - [Routes](#routes)
  - [OCP Streaming Boot Payloads](#ocp-streaming-boot-payloads)
  - [AES Mode](#aes-mode)
  - [Programming Flowchart {#programming-flowchart}](#programming-flowchart-programming-flowchart)
  - [Descriptor](#descriptor)
- [Caliptra Subsystem Fuse Controller](#caliptra-subsystem-fuse-controller)
  - [Partition Details](#partition-details)
    - [Key Characteristics of Secret Partitions](#key-characteristics-of-secret-partitions)
  - [Partition-Specific Behaviors](#partition-specific-behaviors)
    - [Life Cycle Partition](#life-cycle-partition)
    - [Vendor Test Partition](#vendor-test-partition)
  - [Locking the Validated Public Key Partition](#locking-the-validated-public-key-partition)
  - [Hardware Integrity Checker](#hardware-integrity-checker)
    - [Purpose](#purpose)
  - [Debug Intent Secret Zeroization](#debug-intent-secret-zeroization)
    - [Effective debug intent](#effective-debug-intent)
    - [Secret hardware-digest read masking](#secret-hardware-digest-read-masking)
    - [Secret partition zeroization](#secret-partition-zeroization)
    - [`SECRET_DIGEST_READ_LOCK`](#secret_digest_read_lock)
  - [Notes](#notes)
  - [General Guidance](#general-guidance)
    - [Reset Considerations](#reset-considerations)
    - [Programming Already Programmed Regions](#programming-already-programmed-regions)
- [Caliptra Subsystem Life Cycle Controller](#caliptra-subsystem-life-cycle-controller)
  - [Caliptra Subsystem, SOC Debug Architecture Interaction](#caliptra-subsystem-soc-debug-architecture-interaction)
  - [Caliptra Subsystem LCC State Definitions](#caliptra-subsystem-lcc-state-definitions)
  - [DFT \& DFD Life-cycle States](#dft--dfd-life-cycle-states)
  - [LCC State and State Decoder Output Ports](#lcc-state-and-state-decoder-output-ports)
  - [TAP Pin Muxing](#tap-pin-muxing)
    - [How does Caliptra Subsystem enable manufacturing debug mode?](#how-does-caliptra-subsystem-enable-manufacturing-debug-mode)
      - [Flow Explanation](#flow-explanation)
  - [Production Debug Unlock Architecture](#production-debug-unlock-architecture)
    - [Overview of Debug Unlock Initiation](#overview-of-debug-unlock-initiation)
    - [Secure Debug Unlock Protocol](#secure-debug-unlock-protocol)
  - [Masking Logic for Debugging Features in Production Debug Mode (MCI)](#masking-logic-for-debugging-features-in-production-debug-mode-mci)
  - [LCC Interpretation for Caliptra “Core” Security States](#lcc-interpretation-for-caliptra-core-security-states)
  - [Exception: Non-Volatile Debugging Infrastructure and Initial RAW State Operations](#exception-non-volatile-debugging-infrastructure-and-initial-raw-state-operations)
  - [LCC RAW Unlock Token Generation \& Setting](#lcc-raw-unlock-token-generation--setting)
  - [SOC LCC Interface usage \& requirements](#soc-lcc-interface-usage--requirements)
  - [LCC Module: Summarized Theory of operation](#lcc-module-summarized-theory-of-operation)
- [Manufacturer Control Unit (MCU)](#manufacturer-control-unit-mcu)
- [Manufacturer Control Interface (MCI)](#manufacturer-control-interface-mci)
  - [Overview](#overview)
  - [MCI Feature Descriptions](#mci-feature-descriptions)
    - [Control/Status Registers (CSRs)](#controlstatus-registers-csrs)
      - [MCI CSR Access Restrictions](#mci-csr-access-restrictions)
    - [MCI Straps](#mci-straps)
    - [Subsystem Boot Finite State Machine (CSS-BootFSM)](#subsystem-boot-finite-state-machine-css-bootfsm)
      - [CSS-BootFSM Glitch Protection](#css-bootfsm-glitch-protection)
    - [Watchdog Timer](#watchdog-timer)
    - [MCU Mailbox](#mcu-mailbox)
      - [MCU Mailbox Limited Trusted AXI users](#mcu-mailbox-limited-trusted-axi-users)
      - [MCU Mailbox Locking](#mcu-mailbox-locking)
      - [MCU Mailbox Target User](#mcu-mailbox-target-user)
      - [MCU Mailbox SRAM Ownership](#mcu-mailbox-sram-ownership)
      - [MCU Mailbox Status Registers](#mcu-mailbox-status-registers)
      - [MCU Mailbox Fully addressable SRAM](#mcu-mailbox-fully-addressable-sram)
      - [MCU Mailbox SRAM Clearing](#mcu-mailbox-sram-clearing)
      - [MCU Mailbox Interrupts](#mcu-mailbox-interrupts)
      - [MCU Mailbox Errors](#mcu-mailbox-errors)
      - [MCU Mailbox MCU Access](#mcu-mailbox-mcu-access)
      - [MCU Mailbox Address Map](#mcu-mailbox-address-map)
    - [MCU SRAM](#mcu-sram-1)
      - [MCU Hitless Update Handshake](#mcu-hitless-update-handshake)
    - [MCI AXI Subordinate](#mci-axi-subordinate)
    - [MCI Interrupts](#mci-interrupts)
    - [MCI Error handling](#mci-error-handling)
    - [MCI Fuse Storage Support](#mci-fuse-storage-support)
    - [MCU Timer](#mcu-timer)
    - [MCU Trace Buffer](#mcu-trace-buffer)
        - [Trace Source Select (MCU vs Caliptra core)](#trace-source-select-mcu-vs-caliptra-core)
      - [MCU Trace Buffer SW Interface](#mcu-trace-buffer-sw-interface)
      - [MCU Trace Buffer Packet](#mcu-trace-buffer-packet)
      - [MCU Trace Buffer Extraction](#mcu-trace-buffer-extraction)
      - [MCU Trace Buffer Error Handling](#mcu-trace-buffer-error-handling)
  - [MCI Debug](#mci-debug)
    - [MCI Debug Access](#mci-debug-access)
      - [MCI DMI](#mci-dmi)
        - [MCU DMI Enable Control](#mcu-dmi-enable-control)
        - [MCI DMI Interface](#mci-dmi-interface)
        - [MCI DMI Memory Map](#mci-dmi-memory-map)
          - [DMI Only Registers](#dmi-only-registers)
        - [DMI MCU SRAM Access](#dmi-mcu-sram-access)
        - [DMI MCU Trace Buffer Access](#dmi-mcu-trace-buffer-access)
    - [MCI Boot FSM Breakpoint](#mci-boot-fsm-breakpoint)
      - [MCI Boot FSM Breakpoint Flow](#mci-boot-fsm-breakpoint-flow)
  - [MCI Design for Test (DFT)](#mci-design-for-test-dft)
    - [Reset Controls](#reset-controls)
- [Caliptra SS USB2](#caliptra-ss-usb2)
  - [Combo AXI memory map](#combo-axi-memory-map)
  - [Ownership and access](#ownership-and-access)
  - [AXI USER filtering](#axi-user-filtering)
  - [DWORD-only accesses](#dword-only-accesses)

# Scope

This document defines technical specifications for a subsystem design utilizing Caliptra RoT in Subystem Mode. This document, along with [Caliptra Hardware Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraHardwareSpecification.md), shall comprise the Caliptra Subsystem technical specification.

## Document Version

<div align="center">

| Date            |   Document Version | Description       |
|-----------------|--------------------|-------------------|
| Jan 31st, 2025  |   v0p8             | Work in progress  |
| Apr 30th, 2025  |   v1p0-rc1         | Initial release candidate of Caliptra Gen 2.0 Subsystem Documents.<br>Specifcations updated with:<br> - Updated details on component features (MCU mailbox, MCU trace buffer, MCI error aggregation, FC fuse zeroization)<br> - Details on design connectivity with top-level ports<br> - Port and register updates  |
| Oct 12th, 2025  |   v2p1             | Final release of Caliptra Subsystem 2.1 |
| Nov 13th, 2026  |   v2.2.0-rc1       | Release candidate documentation for Caliptra Subsystem 2.2.0; see the [release notes](../Release_Notes.md) for pinned dependencies and known issues. |
| Dec 15th, 2026  |   v2.2.0           | Final release documentation for Caliptra Subsystem 2.2.0. |

</div>

# Caliptra Subsystem Requirements

## Definitions
- RA: Recovery Agent / Streaming boot Agent
- MCI: Manufacturer Control Interface
- MCU: Manufacturer Control Unit

## Caliptra-Passive-Mode (Legacy)

SOC manages boot media peripherals and Caliptra is used as Root of trust for measurements.

## Caliptra-subsystem-mode

Caliptra owns the recovery interface (peripheral independent) and Caliptra is THE RoT of the SoC. Any SOC specific variables that needs to be stored and retrieved securely from NV storage is handled using Caliptra.

## Caliptra Subsystem Architectural Requirements

1. MCU [Manufacturer Control Unit] runs Manufacturer specific FW authenticated, measured & loaded by Caliptra at boot time.
2. MCU will use Caliptra RT FW to auth/measure/load all of the FW belonging to the SOC.
3. MCU ROM/FW on MCU should be capable of performing SOC specific initialization.
4. MCU ROM/FW should be able to perform SoC management functions including performing reset control, SoC specific security policy enforcement, SOC initial configuration (eg. any GPIO programming, glitch detection circuits, reading/moving non-secret fuses etc.).

- Note: Widgets that toggle the reset or other wires that set security permissions are SOC specific implementations.

6. Fuse controller for provisioning Caliptra fuses -> IFP (In-field programmable) fusing is performed by MCU RT; SW partition fuses in fuse controller are managed by MCU (ROM or RT); Caliptra HW is responsible for reading the secret fuses (Caliptra ROM, MCU ROM or any other SOC ROM or any RT FW should NOT have access to read the secret fuses in production).
7. Recovery stack must be implemented. Please refer to I3C and USB recovery section for more details and references.
MCU has access to the OCP Recovery registers in I3C and USB. Before Caliptra firmware is online, MCU sets initial placeholder values, such as `PROT_CAP`, `DEVICE_ID`, and `DEVICE_STATUS`. After Caliptra firmware is online, Caliptra owns the Recovery register updates to facilitate the Streaming Boot flow. MCU still handles `DEVICE_RESET` requests, and MCU reports fatal errors in `DEVICE_STATUS`.
8. Supports silicon t0 boot to load and run required FW across chiplets.
9. OCP recovery stack is implemented in Caliptra for Caliptra-subsystem-mode
10. MCU SRAM (or part of the SRAM that is mapped for Code/Data execution) should be readable/writeable ONLY by Caliptra until Caliptra gives permission to MCU to use it.
11. Caliptra can only load its FW, SOC manifest and MCU FW by reading the recovery interface registers.
12. Caliptra ROM should know the offset of the recovery interface at its boot time. SOC has a choice to program this interface using MCU ROM or Hard strapped register address at integration time (Hard strapping at SOC integration time is recommended)
13. Caliptra HW must know the offset of the registers where secrets (UDS, FE) and assets (PK hashes) exist at boot time. These should be hard strapped/configured at integration time.
14. Caliptra ROM must know the address to where UDS-seed needs to be written to; this address should be hard strapped/configured at integration time.
15. Any registers holding secrets/assets in fuse controller must follow the same rules as Caliptra 1.0/2.0 fuse register requirements (eg. clear on debug, clear on read once etc.)
16. MCU SRAM and ROM sizes should be configurable at SOC integration time.

## Caliptra Subsystem HW Requirements

### Caliptra 2.0/2.1 HW requirements (Subsystem Support)

1. Full AXI read/write channels (aka AXI manager) for subsystem (for MCU and Caliptra)
    a. For backward compatibility, AXI mgr. interface can be a no-connect and that configuration is validated.
2. HW logic/Programmable DMA

- Read MMIO space for variable length.
- Data returned from the above read can be exposed directly to the FW OR allow it to be written to a subsystem/SOC destination as programmed by ROM/FW.
- Programmable logic to allow for SOC directed writes (from FW or from the above route back) to be sent through the SHA accelerator.
- If AES engine accelerator is integrated into Caliptra, then implement decryption before sending the writes back to the destination programmed by the ROM/FW.
- This widget should have accessibility in manufacturing and debug mode over JTAG (can be exposed using the same JTAG interface as Caliptra 1.0). Ensure through validation that no asset can be read using this widget in those modes.

3. Expand manuf flow register to include UDS programming request steps
4. SoC Key Release HW for OCP L.O.C.K.

- Caliptra Core AXI DMA transfers the MEK from Key Vault slot 23 to the SoC destination specified by `cptra_ss_strap_key_release_base_addr_i`, with the size specified by `cptra_ss_strap_key_release_key_size_i`.
- Key release is allowed only after Caliptra ROM sets `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS`; the destination and size must match the strapped values. See [Caliptra Core Key Release](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraHardwareSpecification.md#key-release).
- A separate SoC Key Vault is not implemented inside Caliptra Subsystem. SoC-side key storage is the integrator's responsibility, including access control, DFT/side-channel protection, and read-once-and-clear semantics.

### Caliptra 2.2 HW requirements (Subsystem Support)

1. Shall include Dual-noise source support

   Two independent physical noise sources are carried to the subsystem boundary,
   each with its own external request output, so an integrator can attach two
   distinct noise-generation technologies:

   - Source 0 (primary): `cptra_ss_cptra_core_etrng0_req_o`,
     `cptra_ss_cptra_core_itrng0_data_i`, `cptra_ss_cptra_core_itrng0_valid_i`
   - Source 1 (secondary): `cptra_ss_cptra_core_etrng1_req_o`,
     `cptra_ss_cptra_core_itrng1_data_i`, `cptra_ss_cptra_core_itrng1_valid_i`
   - Mode select: `cptra_ss_cptra_core_itrng1_en_i`

   Inside the Caliptra core each source is conditioned by its own `entropy_src`,
   and the `entropy_combiner` merges the two conditioned outputs as
   `SHA3-384(ES0||ES1)` into the single CSRNG seed. When
   `cptra_ss_cptra_core_itrng1_en_i` is 0 the combiner is transparently bypassed
   (source 0 straight to CSRNG) and the source-1 pins may be left unconnected, so
   single-noise-source integrations are unaffected. See the Caliptra Core
   hardware specification, *Dual iTRNG entropy combiner*, for the combiner
   architecture, its ROM power-on KAT, and the write-once AHB lock.

2. Shall upgrade ABR to the latest source (ABR 3.0)
3. Shall include dual-core lockstep (DCLS) for the Caliptra Core VeeR EL2.

### Caliptra 2.0/2.1 HW requirements (Not subsystem related)

1. Ability to use two or more cryptos concurrently
2. Change APB -> AXI-Sub with the same capabilities (AXI USERID filtering replaces PAUSER based filtering, multiple targets for SHA acc, mailbox, fuses, registers etc. all)

### Caliptra Potential Future HW Features

1. Parity support on AXI-SUB & MGR
2. MCU VeeR Data caching

### MCU HW requirements

1. MCU should not be in the FIPS boundary and must not have any crypto functions. MCU must use Caliptra for any security flows (eg. security policy authorization) or traditional RoT support (eg. SPDM).
2. MCU VeeR must support PMP & User mode.
3. MCU AXI is directly connected to the SOC fabric in a way that allows a MMIO based control of the SoC as required for SOC security, manageability and boot functionality.
4. MCU HW should add AXI-ID without any involvement of the ROM or FW running on the MCU; Implying any AXI access out of MCU (LSU side) should carry MCU USERID that HW populates.
5. MCU executes from a SRAM that is at subsystem level.
6. MCU uses instruction cache for speed up
7. It is required that all NV read/writes (eg. NV variables in flash) that require a RoT support to securely store/restore must go through Caliptra.
8. NV-storage peripheral shall be built in such a way that it will only accept transactions from MCU.
9. Support for MCU first fetch vector to direct towards MCU SRAM post reset

### Caliptra 2.0/2.1 Subsystem Components HW requirements
   
#### Fabric

1. AXI Interconnect connects Caliptra, I3C, Fuse Controller, Life Cycle Controller, MCU and its memory components with the rest of the SOC.

- **Note:** Because each SOC integration model is different, AXI interconnect is NOT implemented by the subsystem but subsystem must validate using an AXI interconnect VIP to ensure all the components operate per the flows documented in this specification.
- For the VIP interconnect configuration, all subtractively decoded transactions are sent towards SoC. AXI interconnect & Subsystem is validated with the assumption that all of them are running on the same clock domain.

2. AXI USER identities, propagation, and access filtering must follow the [AXI interconnect integration requirements](CaliptraSSIntegrationSpecification.md#connecting-axi-interconnect).

#### MCU SRAM

1. Since it's used for instruction and data execution – therefore requires AXI Sub with USERID filtering.
2. Provide JTAG accessibility to allow for SRAM to be populated in a secured debug mode at power on time (debug policies will be same as Caliptra)
3. MCU SRAM should have an aperture that can only be unlocked by Caliptra after it loads the image
4. MCU SRAM has an aperture for MCU ROM to use part of the SRAM as a stack for its execution.
5. MCU SRAM supports an aperture to be used as a MCU Mailbox.

#### MCU ROM
- MCU ROM also needs to have AXI Sub for any data access from MCU and thereby requires AXI-ID/USERID filtering.

#### I3C

1. I3C on AXI interconnect with AXI Subordinate
2. Spec 1.1.1 aligned, but only with optional features that are required per PCIe ECN # <>
3. AXI Sub must be supported.
4. UserID to MCU and Caliptra
5. AXI USER filtering on the I3C AXI subordinate. When filtering is enabled, only the MCU and Caliptra DMA identities can access the I3C registers. I3C does not lock MCU out of the recovery registers. See [I3C AXI USER Filtering](CaliptraSSIntegrationSpecification.md#i3c-axi-user-filtering).
Stretch Goal (Met in 2.0/2.1): DMA data payload back to destination (Caliptra)

#### Fuse Controller

1. AXI sub interface
2. Secrets (separate USERID and access constraints) vs SW partition separation
3. Registers implemented for “Secrets” should follow the same rules as Caliptra (no scan, clear on specific life cycle/security states)
4. Life cycle transition shall be implemented in hardware with no ROM/FW implementation and provides redundancy against fault & glitch attacks in the digital logic itself.
5. SOC debug in production mode shall be supported with the help Caliptra through post quantum resilient algorithms.
6. When debug mode is intended to be enabled & when enabled, all secrets/assets as defined should be wiped and provide the indication to SOC for any secrets/assets it may have.

#### MCI
- HW logic to move secret fuses from Fuse controller to Caliptra (2.0/2.1 note: Implemented by MCU ROM for all non-secret fuses and secret fuses directly go to Caliptra core without any ROM or additional HW involvement).

### Caliptra 2.2 Subsystem Components HW requirements

#### USB

1. USB2 integration with streaming boot support
2. USB2 shall implement two devices - one for Caliptra subsystem usage and one for SOC usage
3. USB2 access must follow the [ownership and AXI USER filtering policy](#ownership-and-access) and [DWORD-only access requirement](#dword-only-accesses).

## Caliptra Subsystem Hardware Block Diagram

*Figure: Caliptra 2.0/2.1 Subsystem Block Diagram*

![](https://github.com/chipsalliance/Caliptra/blob/main/doc/images/Subsystem.png)

*Figure: Caliptra 2.2 Subsystem Block Diagram*
![](./images/CSS2p2.png)
*Notes:*
1. If an integration chooses to use USB for all the SOC/Platform facing flows, then it has an integration option to remove I3C
2. SOCs will also have a choice of keeping both USB2 and I3C (USB2 shall always be there)
   
# Caliptra Subsystem Architectural Flows

Please refer to [Caliptra Security Subsystem Specification](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#caliptra-security-subsystem) for more details.

Streaming boot requires selecting the intended recovery interface through MCI `HW_CAPABILITIES.STREAMING_BOOT_SELECT` before Caliptra is released from reset. AXI streaming boot uses the I3C selection and [external SOC recovery signal muxing](CaliptraSSIntegrationSpecification.md#recovery-interface-base-address-straps). See the [subsystem boot sequence](#subsystem-boot-finite-state-machine-css-bootfsm) for the selection and locking requirements, including the MCU-No-ROM-Config case.

## USB Streaming Boot

USB streaming boot uses the OCP Secure Firmware Recovery v1.1 interface on
Device 0 (DEV0), endpoint 0 (EP0). DEV1, the Hub, and other endpoints do not
provide this recovery path. Standard requests to DEV0 use its legacy device
controller and MCU firmware; hardware services claimed OCP Recovery control
transfers without an MCU dispatch for each command. See the
[USB recovery architecture](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#dev0-ocp-recovery)
and the [command-level flow](CaliptraSSUSBRecoveryDiagram.md).

```mermaid
sequenceDiagram
    autonumber
    participant RA as Recovery Agent (USB host)
    participant MCU as Device firmware (MCU)
    participant USB as USB hardware (DEV0)
    participant CP as Caliptra firmware
    MCU->>USB: Install descriptors and capability policy, initialize EP0, and connect
    RA->>USB: Reset and enumerate
    USB->>MCU: Notify legacy EP0 requests
    MCU->>USB: Service enumeration requests
    CP->>USB: Publish recovery status and platform configuration
    RA->>USB: Discover capabilities and poll status
    RA->>USB: Select recovery image and configure FIFO image size
    loop Until the complete image is transferred
        RA->>USB: Write until the batch is full or the image is complete
        USB-->>CP: Indicate a published batch is available
        CP->>USB: Drain the batch using Caliptra DMA
    end
    RA->>USB: Request image activation
    USB-->>CP: Indicate activation request
    CP->>CP: Authenticate the image according to firmware policy
    CP->>USB: Acknowledge activation with a W1C write
    alt Authentication fails
        CP->>USB: Publish failure status
    else Authentication passes
        CP->>CP: Activate according to firmware policy
        CP->>USB: Publish next-stage request or success
    end
    RA->>USB: Poll recovery status
```

USB asserts `payload_available` to publish a full FIFO or a nonempty final
batch. The final batch is ready when the total number of DWORDs accepted into
the FIFO for the image reaches the programmed `IMAGE_SIZE`. The signal stays
asserted until the FIFO drains to empty.

Batch availability is not an activation request. Caliptra may drain batches
before activation, but ROM and runtime firmware must wait for `image_activated`
before processing the image, including authentication and activation. The host
can request activation after the complete image has been transferred.
On USB, `image_activated` shows only that the stored activation byte is `0x0f`.
It does not show that the image is complete or that the host write completed
without a STALL. Caliptra firmware must treat it as an untrusted request; see
the [Caliptra firmware procedure](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#caliptra-firmware-drain-and-process-the-image).

The selected USB and I3C Recovery interfaces provide Caliptra with common
register offsets and the `payload_available` and `image_activated` indications.
The MCI `HW_CAPABILITIES.STREAMING_BOOT_SELECT` selects the recovery base
strap and the two inputs to Caliptra; I3C is selected by `01`, and USB by
`00` or the unsupported/reserved selections. The SoC must connect the selected
transport's output indications to its corresponding inputs. These are DMA
recovery indications, not the USB device or endpoint interrupts used by MCU
firmware.

Offsets from each selected Recovery base match for the Caliptra streaming
path: `DEVICE_STATUS` at `0x030`, `RECOVERY_CTRL` at `0x03c`,
`RECOVERY_STATUS` at `0x040`, `INDIRECT_FIFO_CTRL` at `0x048`,
`INDIRECT_FIFO_STATUS` at `0x050`, and `INDIRECT_FIFO_DATA` at `0x068`.
They do not imply identical physical base addresses, host protocols, optional
commands, diagnostics, or access side effects. Both transports report an
activation request when `RECOVERY_CTRL.ACTIVATE_REC_IMG` holds `0x0f`, and
firmware acknowledges that request by writing `0x0f` to the field.
Neither transport enforces per-register ownership in hardware. Every
authorized identity, including MCU, has the same access to
all Recovery registers. This includes `INDIRECT_FIFO_DATA` reads, which remove
image DWORDs, and `INDIRECT_FIFO_CTRL` writes. On USB, it also includes
`CALIPTRA_CTRL` writes (see [Ownership and access](#ownership-and-access)).

OCP Recovery v1.1 section 9.2 defines `RECOVERY_CTRL.ACTIVATE_REC_IMG` and
`DEVICE_RESET.RESET_CTRL` as requests that the device clears. On USB, a
Recovery Agent write replaces the request byte with the supplied value.
A firmware EXT write instead treats that byte as a write-one-to-clear
(W1C) mask: ones clear the corresponding bits; zeros preserve them. The
other writable fields (`CMS` and `REC_IMG_SEL`, or `FORCED_RECOVERY` and
`IF_CTRL`, respectively) remain ordinary RW. Preserve their intended values
when acknowledging a request with a DWORD write. `INDIRECT_FIFO_CTRL.RESET`
remains a self-clearing FIFO reset request on either USB or EXT.
See the
[register reference](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=)
for each transport's access semantics, and the
[integration obligations](CaliptraSSIntegrationSpecification.md#usb-recovery-bring-up-and-error-handling).

## I3C Streaming Boot (Recovery) Interface

The I3C recovery interface acts as a standalone I3C target device for recovery. It will have a unique address compared to any other I3C endpoint for the device. It will comply with I3C Basic v1.1.1 specification. It will support I3C read and write transfer operations. It must support Max read and write data transfer of 1-256B excluding the command code (1 Byte), length (2 Byte), and PEC (1 Byte), total 4 Byte I3C header. Therefore, max recovery data per transfer will be limited to 256-byte data.

I3C recovery interface is responsible for the following list of actions:

1. Responding to command sent by Recovery Agent (RA)
2. Updating status registers based on interaction of AC-RoT and other devices
3. Asserting / Deasserting “payload_available” & “image_activated” signals

### Streaming Boot (Recovery) Interface hard coded logic

Hardware registers size is fixed to multiple of 4 bytes, so that firmware can read or write with word boundary. Address offset will be programmed outside of the I3C device. Register access size must be restricted to individual register space and burst access with higher size must not be allowed.

*Figure: I3C Streaming Boot (Recovery) Interface Logic Block Diagram*

![](./images/I3C-Recovery-IFC.png)

### Hardware Registers

Hardware registers size is fixed to multiple of 4 bytes, so that firmware can read or write with word boundary. Address offset will be programmed outside of the I3C device. Register access size must be restricted to individual register space and burst access with higher size must not be allowed.

**Note:** Accessing the same address for INDIRECT_FIFO_DATA register will write or read the FIFO. It will not be available to access randomly as specified by the specification.

The recovery registers occupy `I3CCSR.I3C_EC.SecFwRecoveryIf` within the I3C CSR address space. The [I3C top-level RDL](https://github.com/chipsalliance/i3c-core/blob/main/src/rdl/registers.rdl) places `I3C_EC` at `EC_offset`; the [extended-capability RDL](https://github.com/chipsalliance/i3c-core/blob/main/src/rdl/ec_registers.rdl) allocates `SecFwRecoveryIf` within that region. The [recovery register RDL](https://github.com/chipsalliance/i3c-core/blob/main/src/rdl/secure_firmware_recovery_interface.rdl) defines the block layout, beginning with `EXTCAP_HEADER` followed by `PROT_CAP_0`.

See the [I3C recovery register reference](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.I3CCSR.I3C_EC.SecFwRecoveryIf) for register offsets and example subsystem addresses. SoC address allocation and strap connections are described in [Recovery Interface Base Address Straps](CaliptraSSIntegrationSpecification.md#recovery-interface-base-address-straps).

### Streaming Boot (Recovery) Interface Wires

1. **Payload available**

- DMA assist waits for `payload_available` before draining a batch. In normal
  I3C mode, the receiver waits for the complete FIFO write transaction and,
  when PEC error detection is enabled, checks its PEC before executing the
  write. Bypass mode does not use this command validation.
- In normal I3C mode, `payload_available` is raised when the FIFO is full or
  when activation is requested with data in the FIFO. In bypass mode, FIFO
  full, activation, or `REC_INTF_CFG.REC_PAYLOAD_DONE` can raise it. When
  the raising condition has ended, the indication clears when the FIFO is
  empty, not on the first read. Final partial-batch publication can therefore
  depend on activation in I3C. USB does not wait for activation; see the
  batch publication rule in [CMS Image FIFO](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#cms-image-fifo).

2. **Image_activated**

- I3C asserts `image_activated` when `RECOVERY_CTRL.ACTIVATE_REC_IMG` is `0x0f`.
- After image processing, ROM clears the request using the
  [selected transport's access semantics](#usb-streaming-boot).

### I3C Streaming Boot (Recovery) Flow

Please refer to [Caliptra Subsystem OCP Streaming Boot Sequence](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#caliptra-subsystem-streaming-boot-sequence).

*Figure: Caliptra Subsystem I3C Streaming Boot (Recovery) Flow*
![](./images/CSS-Recovery-Flow.png)

### Caliptra ROM Requirements for OCP Streaming Boot

Caliptra firmware must follow these rules when implementing the OCP Streaming Boot flow:
* Caliptra ROM and RT Firmware may drain published FIFO batches before the
  activation request. They must wait for "image_activated" before processing
  the image and must perform the required authentication before activation.
* When image is sent to Caliptra Subsystem, Caliptra ROM & RT firmware must program DMA assist according to the rules defined in [OCP Streaming Boot Payloads](#ocp-streaming-boot-payloads).
* Once the image is processed, Caliptra ROM & RT firmware must clear the
  activation request via DMA using the selected transport's access semantics.

### I3C and Caliptra-AXI Interactions

Received transfer data can be obtained by the driver via a read from XFER_DATA_PORT register. Received data threshold is indicated to BMC by the controller with TX_THLD_STAT interrupt if RX_THLD_STAT_EN is set. The RX threshold can be set via RX_BUF_THLD. In case of a read when no RX data is available, the controller shall raise an error on the frontend bus interface (AHB / AXI).

## AXI Streaming Boot (Recovery) Interface

This feature allows streaming data or firmware by MCU over the AXI bus of the I3C module which is repurposed as a streaming boot interface while disabling I3C usage.

For AXI streaming boot, set MCI `HW_CAPABILITIES.STREAMING_BOOT_SELECT` to I3C and provide recovery signal muxing outside Caliptra Subsystem. Follow the [external AXI block instantiation and connection requirements](CaliptraSSIntegrationSpecification.md#soc-integration-requirements) (`CSS_I3C_1`, `CSS_I3C_2`, and `CSS_I3C_5`) and [recovery address strap guidance](CaliptraSSIntegrationSpecification.md#recovery-interface-base-address-straps).

### AXI Streaming Boot Flow implementation

The AXI Streaming Boot flow reuses the logic already present in the I3C core used in the Caliptra-SS design, with a runtime option essentially bypassing most of the I3C core communication logic (including the I3C recovery flow logic).
The loopback functionality is configurable via the [REC_INTF_CFG](https://chipsalliance.github.io/i3c-core/registers.html#rec-intf-cfg-register) CSR which is set to I3C mode by default.
Streaming boot CSRs are accessible over AXI.
In both I3C and AXI streaming boot modes, I3C AXI access must comply with [I3C AXI USER Filtering](CaliptraSSIntegrationSpecification.md#i3c-axi-user-filtering).
The logic is implemented so that the streaming boot implementation in the Caliptra core (HW & ROM) can operate without any changes.
In order to enable setting W1C streaming boot registers, AXI streaming mode introduces an additional register - `REC_INTF_REG_W1C_ACCESS`.

### AXI Streaming Boot Handler

In the regular (I3C) mode of the core, the Streaming Boot (Recovery) Handler strongly relies on the communication with the I3C Core internal logic by interfacing with TTI Queues.
The bypass implementation modifies the I3C Core logic to allow direct access over the AXI bus to the structures specified by the OCP Streaming boot for compliance with the [Caliptra Subsystem Streaming Boot Sequence](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#caliptra-subsystem-streaming-boot-interface-hardware).

The default design of the Streaming Boot Handler includes many blocks specifically designed to translate I3C bus traffic into recovery messages.
It also automatically responds to the I3C commands by writing transaction descriptors and data for the TTI Queues.

*Figure: Streaming Boot (Recovery) Handler in the I3C Core*
![](images/AXI-Recovery-Handler.png)

In order enable the AXI streaming boot mechanism while reusing the existing logic and keeping compliance with Caliptra, the I3C core provides a custom bypass feature allowing direct communication with the Streaming Boot Handler via the AXI bus.
The bypass disables the I3C communication logic.
Data is routed from the TTI TX Queue to the Recovery Executor block, and written directly to the Indirect Data FIFO.
The Caliptra ROM can access the data from the Indirect FIFO over the AXI bus (the same way it does in the regular I3C streaming boot flow).
The dataflow in bypass mode (marked with green arrows) is depicted in the diagram below.

*Figure: AXI Streaming Boot Handler in I3C Bypass Mode*
![](images/AXI-Recovery-Handler-Bypass.png)

### AXI Streaming Boot CSRs

With the bypass feature enabled, the FIFO status CSRs in the Streaming Boot CSR file will be updated by the Streaming Bott Handler module.
However, some registers like e.g. `INDIRECT_FIFO_CTRL` which are updated by I3C commands in a standard streaming boot flow, will have to be accessed and configured properly from the software running on the Caliptra MCU via the AXI bus.
All configurable registers are writable from software, read only registers provide status information about Streaming Boot Handler internals, e.g. details about size and fill level of the Indirect FIFO.

# Caliptra Core AXI Manager & DMA assist

SOC\_IFC includes a hardware-assist block that is capable of initiating DMA transfers to the attached SoC AXI interconnect. The DMA transfers include several modes of operation, including raw transfer between SoC (AXI) addresses, moving data into or out of the SOC\_IFC mailbox, directly encrypting/decrypting images with the AES block, and directly driving data through AHB CSR accesses to datain/dataout registers. One additional operating mode allows the DMA engine to autonomously wait for data availability via the OCP Recovery interface (which will be slowly populated via an I3C or similar interface).

Caliptra arms transfers by populating a transaction descriptor to the AXI DMA CSR block via register writes over the internal AHB bus. Once armed, the DMA will autonomously issue AXI transactions to the SoC until the requested data movement is completed. The DMA uses an internal FIFO to buffer transfer data. For any transfer using AXI Writes (Write Route is not disabled), the DMA waits until sufficient data is available in the FIFO before initiating any AXI write requests.

When arming the engine, Caliptra firmware is expected to have information about available AXI addresses that are legal for DMA usage. The DMA can facilitate transfer requests with 64-bit addresses. DMA AXI Manager logic automatically breaks larger transfer sizes into multiple valid AXI burst transfers (max 4KiB size), and legally traverses 4KiB address boundaries. The DMA AXI Manager supports a maximum transfer size of 2 GiB in total. A transfer that uses the mailbox as its source or destination is limited to the mailbox size. A key release from the Key Vault must transfer exactly the configured key-release size. The DMA rejects a command that does not meet these limits. FIXED AXI bursts are allowed, to facilitate a FIFO-like operation on either read or write channels.

![](./images/Caliptra-AXI-DMA.png)

## AXI Feature Support

The DMA assist initiates transactions on the AXI manager interface in compliance with the AXI specification. The generated AXI transactions adhere to the following rules:
- All address requests will be aligned to the data width of the interface, which is configured as 32-bit in the 2.0 release.
- The DMA will not issue Narrow transfers. That is, AxSIZE will always be set to match the data width of the interface (4 bytes).
- All data lanes are used on all transfers. That is, the AXI manager Write channel will always set WSTRB to all 1s.
- At most, 2 reads and 2 writes will be initiated at any time.
  - When using a non-zero block\_size for the transfer, in accordance with the [Streaming Boot](#Streaming-Boot-Payloads) feature, at most 1 read and 1 write will be issued concurrently.
- All transactions are initiated with AxID = 0, meaning that both reads and writes require in-order responses.
- The maximum burst length initiated is constrained by the following parameters:
  - Any transfer using the INCR burst type is restricted by both the maximum allowable length of an AXI transaction (AxLEN=255 or total byte count of 4KiB, whichever is smaller) and the size of the internal FIFO. In the 2.0 release the internal FIFO is configured with a depth of 512 bytes; the maximum transaction size allowed is 256 bytes, to allow up to 2 transactions to be outstanding at a time. In summary, the transfer size will always be 256 bytes or less (AxLEN = 63), as this is the smallest of (AxLEN = 255 -> 1KiB, 4KiB, and 256 bytes).
  - Any transfer using the FIXED burst type is restricted by the AXI specification to a burst length of 16.
  - When the block\_size field is set to a non-zero value when arming the DMA, all transfers are restricted in size to specified block_size, in bytes.
  - AXI transactions must not cross a 4KiB boundary, per the specification. If the transfer size requires crossing a boundary, the DMA will break it into smaller transactions that will go up to the boundary, then start from the next alignment boundary.

## Routes

In the AXI DMA control state machine, both the read and write interfaces have their own “route”. A route is configured for read and write channels for every DMA operation that is requested. Routes determine how data flows through the DMA block.

Read routes always apply when an AXI read is requested and must be disabled otherwise. Any AXI read pushes the response data into the internal FIFO. The read route determines where this data is ultimately sent when it is popped from the FIFO. For the AHB route, data from the FIFO is populated to the dataout register, where it may be read via AHB by the Caliptra RV core. For the mailbox route, data from the FIFO flows into the mailbox; for these operations, the mailbox address is determined by the destination address register value, with an offset applied based on how many bytes have been written to the mailbox. For the AXI route, data from the FIFO flows into the AXI Write Manager, whereupon it is sent out to AXI on the WDATA signal. For the Read DISABLE route, data output from the FIFO always flows into the AXI write channel. In this case, data originates from a source other than an AXI read, so AXI reads are inactive.

Write routes always apply when an AXI write is requested and must be disabled otherwise. Any AXI write reads data from the internal FIFO before sending it over AXI. The write route determines where this data originates before it is pushed onto the FIFO. For the AHB route, a write to the datain register via AHB results in write data being pushed onto the FIFO. For the mailbox route, data is read from the mailbox and pushed onto the FIFO; for these operations, the mailbox address is determined by the source address register value, with an offset applied based on how many bytes have been read from the mailbox. For the AXI route, data flows from the AXI Read Manager into the FIFO. For the Write DISABLE route, data received on the AXI read channel is always pushed into the FIFO and then sent to an internal destination rather than a destination on the AXI bus, so AXI writes are inactive.

*Example 1: Write Route \== MBOX and Read Route \== DISABLE*

![](./images/Caliptra-AXI-DMA-WR.png)

*Example 2: Read Route \== AHB and Write Route \== DISABLE*

![](./images/Caliptra-AXI-DMA-RD.png)

*Example 3: Read Route \== AXI and Write Route \== AXI*

![](./images/Caliptra-AXI-DMA-RD-WR.png)

## OCP Streaming Boot Payloads

The DMA block supports a special mode of operation that is intended for use in reading Firmware Image Payloads (for Streaming Boot) from the Recovery Interface, present in the Caliptra Subsystem. This operation mode relies on three key control signals: the payload\_available signal input from the recovery interface, the read\_fixed control bit, and the block\_size register (from the DMA control CSR block).

This special mode of operation is only used for AXI Reads. To trigger the DMA to operate in this mode, Caliptra Firmware must program the block\_size register to a non-zero value that is a power-of-two. Caliptra Firmware must also program the read\_fixed control bit. Once the “go” bit is set, causing the DMA to begin operation, the DMA control logic will wait for the payload\_available input to trigger. When this occurs, the DMA controller issues a read that has a size equal to (or smaller) than the configured block\_size (the read may be smaller if required by AXI rules). This process repeats until the amount of data indicated in the byte\_size register has been transferred.

The DMA treats payload\_available as a level signal. After a block read completes, the DMA issues the next block read if payload\_available is still asserted. The recovery interface deasserts payload\_available when the DMA drains the published payload. Integrators must ensure that this deassertion is visible to Caliptra before the AXI `RLAST` of the final DMA read burst that drains the current published payload. Otherwise, the DMA can issue a spurious AXI read request for the next payload before that payload is available. See CSS_Axi_14 in the [SoC Integration Requirements](CaliptraSSIntegrationSpecification.md#soc-integration-requirements).

When programming an AXI to AXI transfer for a Streaming Boot Payload (e.g., to transfer an SoC Firmware manifest into an AXI-attached SRAM), firmware must also follow these rules:
- Programmed value of block\_size must not exceed the largest legal AXI transaction size for a FIXED burst type. The DMA assist has a native data width of 4-bytes, so transaction size is restricted to 64-bytes due to the AXI specification limit of AxLEN == 15 for FIXED transactions.
- Destination address must be aligned to the programmed value of block\_size. For example, if block\_size is set to 64-bytes, destination address must be an integer multiple of 0x40.

In all cases other than reading Recovery Interface Payloads, the block\_size register must be programmed to 0\.

## AES Mode

The DMA block can directly stream images from AXI to AES for decrypt/encrypt, and then stream the processed image over AXI to some SOC storage. This can be done by configuring the AXI DMA as:

- AES Mode == 1
- (optional) aes_gcm_mode in DMA == 1
- Read Route == AXI
- Write Route == AXI
- Block Size == 0 (OCP Stream Boot Disabled)
- Read/Write Fixed == 0
- Source Address == Start of image
- Destination Address == Start address where processed image should be stored
- Configure Byte Count - must be DWORD aligned

Other Read/Write Routes and Block sizes are not supported.

The AXI DMA AES Mode ONLY streams the image into and out of AES. It is Firmware's responsibility to:

1. Fully configure AES before streaming the image via AXI DMA
2. Push the IV, AAD header, and any other data into AES before streaming the image via AXI DMA
3. Retrieve any tags from AES after the image has been processed.

If the input image size is not a multiple of 4 DWORDS, the AES FSM will properly pad the AES input data with 0s. When streaming the image out it reads all 4 DWORDS from the AES, but only writes up to the last DWORD of the image to the destination. If ``aes_gcm_mode`` register is set, at the start of the transfer it updates the GCM shadow byte count and phase registers in AES to the appropriate byte count and GCM_TEXT phase. Before the last block transfer to the AES it will again update the GCM shadow register to the appropriate values.

Input images can be in **little endian** or **big endian**. It is FW's responsibility to configure the AES wrapper's ENDIAN_SWAP register.

If AXI DMA encounters any errors (AXI or other errors) it will finish the transfer and report an error. It is the Firmware's responsibility to clear the error in the AXI DMA and flush the AES if required.

When AXI DMA is using AES Caliptra shall not try to access AES via AHB until AXI DMA has completed.

AES is not directly exposed on the AXI bus for external entities, it is protected behind the AXI DMA and can only be accessed via Caliptra uC AHB or the Caliptra DMA.

*AES Mode: Read Route \== AXI, Write Route \== AXI, AES Mode \== 1*

![](./images/Caliptra-AXI-DMA-AES.png)

## Programming Flowchart {#programming-flowchart}

General Rules:

1. If either Read or Write route is configured to AXI RD \-\> AXI WR, both routes must be configured as AXI RD \-\> AXI WR.
2. Read Route and Write Route must not both be disabled.
3. If Read Route is enabled to any configuration other than AXI RD-\> AXI WR, Write route must be disabled.
4. If Read Route is disabled, Write route must be enabled to a configuration that is not AXI RD \-\> AXI WR.
5. If Read Route is disabled, Read Fixed field is ignored.
6. If Write Route is disabled, Write Fixed field is ignored.
7. Addresses and Byte Counts must be aligned to AXI data width (1 DWORD).
8. Block Size is used only for reads from the Subsystem Recovery Interface. When block size has a non-zero value, the DMA will only issue AXI read requests when the payload available input signal is set to 1, and will limit the size of read requests to the value of block size. For all other transactions (such as AXI writes, or any single-dword access to a subsystem register via the DMA), block size shall be set to a value of 0 for every transaction.
9. AES mode is only valid with Read/Write routes AXI RD -> AXI WR, Read/Write Fixed = 0, and Block Size 0.

Steps:

1. Write Byte Count
2. Write Block Size
3. Write Source Addr (value is ignored if data is from AHB)
4. Write Dest Addr (value is ignored if data is to AHB).
   1. To perform an accelerated SHA operation on incoming read data, firmware sets the Read/Write route to AXI RD-\> AXI WR, and the destination address to the SoC address for the SHA Acceleration data in aperture.
5. Set Interrupt Enables (optional)
6. If Mailbox R/W: Acquire Mailbox Lock
7. If SHA Acc Op:
   1. First acquire Sha Accel Lock via AXI by using this flow (with the AHB-\> AXI WR route) to initiate AXI manager action
   2. Initiate Sha Accel streaming operation via AXI by using this flow (with the AHB-\> AXI WR route) to initiate AXI manager action
   3. Run this operation with the AXI RD \-\> AXI WR route to move data from SoC location into Sha Accelerator
8. If AES Mode:
   1. Fully configure AES with IV/KEY see [AES spec for more details](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraHardwareSpecification.md#aes)
   2. Stream in any header info to AES like AAD
   3. Set read/write routes to AXI
   4. Set AES_MODE in DMA
   5. Set aes_gcm_mode in DMA if this is the AES mode
9. Set Control Register
   1. Set Read/Write Routes
   2. Set Read/Write Fixed=0/1
   3. GO
   4. (All 3 may be single write or separate, GO must be last bit to set)
10. If AHB data: Wait for RD FIFO not empty or WR FIFO not full
   1. Push/Pop data (using Rd Data/Wr Data register offsets) until all requested bytes transferred
   2. If AHB Error – check status0 for Error, then check for “Command Error”
11. Wait for TXN Done Interrupt (or Poll Status0)
12. Read Status0, confirm Busy=0, Error=0

## Descriptor

<https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.axi_dma_reg>

# Caliptra Subsystem Fuse Controller

FUSE controller is an RTL module that is responsible for programming and reading the FUSEs. This module has an AXI interface that is connected to Caliptra Subsystem’s AXI interconnect. This module provides the device with one-time programming functionality, resulting in non-volatile programming that cannot be reversed. This functionality is delivered via an open-source FUSE Controller and a proprietary FUSE/OTP Macro. This RTL module manages the following FUSE partition mapping, which can be found in the [Fuse Controller Memory Map](../src/fuse_ctrl/doc/otp_ctrl_mmap.md).

## Partition Details

The Fuse Controller is configured a total of **16 partitions** (See [Fuse Controller's Fuse Partition Map](../src/fuse_ctrl/doc/otp_ctrl_mmap.md)), while it can support different number of partitions based on SoC product requirements. Secret FUSE partitions are prefixed with the word "Secret" and are associated with specific Life Cycle (LC) states, such as "MANUF" or "PROD." This naming convention indicates the last LC state in which each partition can be provisioned. This is enforced by each partition's `lc_phase` attribute in the fuse map: a partition is write-locked in RAW and in all LC states after its `lc_phase` (e.g., `SW_TEST_UNLOCK_PARTITION` with `lc_phase: "LcStDev"` can be programmed in TEST_UNLOCKED before entering MANUF). Other access restrictions still apply; for example, the Fuse Controller rejects UDS and Field Entropy writes while Caliptra is in debug mode, which includes the TEST_UNLOCKED states.

### Key Characteristics of Secret Partitions

1. **Programming Access:**
   - `UDS_SEED` and `FIELD_ENTROPY` partitions can only be programmed by the Caliptra Core.
   - Secret partitions are buffered, meaning they are stored in registers. They are not sensed (the registers stay zero) when debug intent is asserted before Fuse Controller initialization, except `SECRET_LC_TRANSITION_PARTITION` (see [Debug Intent Secret Zeroization](#debug-intent-secret-zeroization)).
2. **Locking Mechanism:**
   - Write access to a partition can be permanently locked when no further updates are required.
   - To lock a partition, an integrity constant is calculated and programmed alongside the data for that partition.

## Partition-Specific Behaviors

### Life Cycle Partition

- The life cycle partition remains active across all stages and cannot be locked.
- This ensures that the device can transition back to the **RMA** state in case of unexpected failures during production.

### Vendor Test Partition

- The vendor test partition is used for FUSE programming smoke checks during manufacturing.
- Unlike other partitions, ECC uncorrectable errors in this partition do not trigger fatal errors or alerts due to the nature of FUSE smoke checks, which may leave certain FUSE words in inconsistent states.

## Locking the Validated Public Key Partition

<a name="locking-the-validated-public-key-partition"></a>

During firmware authentication, the ROM validates the vendor public keys provided in the firmware payload. These keys, which support ECC, MLDSA, and LMS algorithms, are individually hashed and compared against stored fuse values (e.g., `CPTRA_CORE_VENDOR_PK_HASH_n`). Once a valid key is identified, the ROM locks that specific public key hash and all higher-order public key hash entries for the remainder of the current boot. This ensures that the validated key’s fuse entry remains immutable until the next subsystem reset (warm or cold) re-runs the boot flow. Importantly, the locking mechanism is applied only to the public key hashes. The associated revocation bits, which allow for runtime key revocation, remain unlocked. To support this, the fuse controller (FC) implements two distinct partitions:

1. **PK Hash Partition**
   - **Purpose:**
     - Contains the `CPTRA_CORE_VENDOR_PK_HASH[i]` registers for *i* ranging from 1 to N.
     - Once a key is validated, the corresponding hash and all higher-order hashes are locked by MCU ROM via the volatile lock CSR, making them immutable for the rest of the current boot. The lock clears on any subsystem reset (warm or cold), at which point the FC re-runs OTP init and ROM re-validates.
   - **Layout & Details:**
     - **Partition Items:** `CPTRA_CORE_VENDOR_PK_HASH[i]` where *i* ranges from 1 to N.
       - **Default N:** 1
       - **Maximum N:** 16
       - **Size:** N × 384 bits (each hash is 384-bit)
       - **Programming:**
         - The first key (i=1) is programmed during the manufacturing phase.
         - The remaining keys (if any, i.e., N–1) can be programmed during manufacturing or in the field (production).
     - **Partition Item:**
       - `CPTRA_CORE_VENDOR_PK_HASH_VALID` is used to indicate which of the N keys is valid. Therefore, the length is N to support N-bit hot-encoding.

2. **PK Hash Revocation Partition**
   - **Purpose:**
     This partition stores runtime-updateable revocation bits and PQC type information.
   - **Layout & Details:**
     - For each vendor public key (`VENDOR_PK_HASH[i]`), the partition contains:
       - **ECC Revocation Bits:** 4 bits (e.g., `CPTRA_CORE_ECC_REVOCATION[i]`)
       - **LMS Revocation Bits:** 32 bits (e.g., `CPTRA_CORE_LMS_REVOCATION[i]`)
       - **MLDSA Revocation Bits:** 4 bits (e.g., `CPTRA_CORE_MLDSA_REVOCATION[i]`)
       - **PQC Key Type Bits:** 1-bit one-hot encoded selection (e.g., `CPTRA_CORE_PQC_KEY_TYPE[i]`)
     - **Attributes:**
       - This partition is kept separate from the PK hash partition to allow for runtime updates even after the validated public key is locked.
3. **Volatile Locking Mechanism**

  - The FC implements volatile write locks with sticky W1S CSRs. Each lock bit is effectively write-once per boot: writing a 1 sets the selected lock bit; writing 0 cannot clear an already-set bit. Once set, the bit remains set for the rest of the current boot and clears on the next subsystem reset (warm or cold), at which point the FC re-runs OTP init.
  - `MANUF_PK_HASH_VOLATILE_LOCK` bit 0 locks `CPTRA_CORE_VENDOR_PK_HASH_0` and `CPTRA_CORE_PQC_KEY_TYPE_0` in `VENDOR_HASHES_MANUF_PARTITION`. This is a volatile-only manufacturing safety lock; lifecycle state already prevents MANUF partition writes after manufacturing closure.
  - `VENDOR_PK_HASH_VOLATILE_LOCK` bit i locks production vendor hash i+1 (`CPTRA_CORE_VENDOR_PK_HASH_1` through `CPTRA_CORE_VENDOR_PK_HASH_N`) and the associated PQC key type entry.
  - If OCP L.O.C.K. ratchet seed partitions are enabled by the integrator, `RATCHET_SEED_VOLATILE_LOCK` bit i locks ratchet seed partition `CPTRA_SS_LOCK_HEK_PROD_i`. The CSR is a fixed 32-bit W1S register and is always present in the SoC address map regardless of `num_ratchet_seed_partitions`, but only the first `num_ratchet_seed_partitions` bits carry semantic meaning; bits beyond that index are reserved/RAZ. When `num_ratchet_seed_partitions == 0` the CSR remains accessible for SW ABI stability but never gates a partition.
  - These fields are bit masks with one bit per lock target; they are not threshold or ordinal encodings.
     - **Example:**

       ```c
       // Lock CPTRA_CORE_VENDOR_PK_HASH_3 and its associated PQC key type.
       write_register(otp_ctrl.VENDOR_PK_HASH_VOLATILE_LOCK, 1u << 2);
       // This operation disables any further write updates to the validated public key fuse region.
       ```

  -  The ROM polls the [`STATUS`](../src/fuse_ctrl/doc/registers.md#status) register until the Direct Access Interface (DAI) returns to idle, confirming the completion of the lock operation. If any errors occur, appropriate error recovery measures are initiated.
  - Once locked, the PK hash partition cannot be modified, ensuring that the validated public key remains unchanged, thereby preserving the secure boot chain.
  - If there needs to be update or programming sequence in PK_HASH set, it needs to be in ROM execution time based on a valid request, which requires a subsystem reset (warm or cold) to clear the volatile lock and re-enter ROM.
  - The PK hash revocation partition remains unlocked. This design allows the chip owner to update revocation bits and PQC type settings at runtime, enabling the dynamic revocation of keys without affecting the locked public key.

---

## Hardware Integrity Checker

Once partitions are locked, the hardware integrity checker performs two primary integrity checks to ensure the consistency of the volatile buffer registers:

1. **ECC Protection:**
   - All buffered partitions include additional ECC protection (8-bit ECC for each 64-bit block), which is monitored concurrently.

2. **Digest Verification:**
   - The digest of each partition is recomputed at semi-random intervals and compared to the digest stored alongside the partition.

### Purpose

These integrity checks verify whether the contents of the buffer registers remain consistent with the calculated digest. They do not verify the consistency between storage flops and the FUSE.

---

## Debug Intent Secret Zeroization

As a defense-in-depth enhancement, the Fuse Controller hides the hardware digests of provisioned secret partitions from software while debug intent is asserted.

### Effective debug intent

MCI forms the centralized debug-intent signal distributed across the Caliptra Subsystem (including the Fuse Controller) as the logical **OR** of two sources:

- The **physical debug-intent strap**, captured once during the cold-boot reset window into the `SS_DEBUG_INTENT` register.
- The **`SS_DEBUG_INTENT_MCU`** register — a write-1-set (W1S) bit that MCU ROM (or the SoC Config Agent) may set over AXI, but only before `SS_CONFIG_DONE_STICKY` is set. It is retained across warm reset and cleared only on cold reset, and once set it cannot be cleared by software (a write of 0 has no effect). This lets the MCU assert debug intent from a register write instead of relying solely on the GPIO strap.

The physical strap is sampled *before* the Fuse Controller initializes, so partitions are never sensed when the strap drives debug intent. `SS_DEBUG_INTENT_MCU` can be set by MCU ROM *after* the Fuse Controller has already sensed the partitions; in that case the buffers already hold the provisioned values, but the digest-read masking below still prevents software from reading the real digests.

### Secret hardware-digest read masking

While debug intent is asserted, every secret partition that carries a hardware digest — **including** `SECRET_LC_TRANSITION_PARTITION` — hides its digest from software:

- The named digest CSR returns only a **provisioned indicator**: all-ones when the sensed digest is non-zero (provisioned), or zero when the sensed digest is zero (unprovisioned, or flushed by the zeroization below). The real digest value is never returned.
- The Direct Access Interface (DAI) hardware-digest read returns zero.

### Secret partition zeroization

In addition, when debug intent is asserted before Fuse Controller initialization (i.e., driven by the physical strap before sensing), every secret partition that carries a hardware digest **except** `SECRET_LC_TRANSITION_PARTITION` is flushed:

- The partition is not sensed into its buffer registers; the buffer contents stay at their reset value (zero).
- The PRESENT scrambler key used to descramble the partition is forced to zero, so no `RndCnstKey`-derived value is latched into the scrambler key state.
- The background integrity and consistency checks are acknowledged without accessing the fuse macro, so they neither run nor fail for these partitions.
- Because the buffer stays zero, the digest-read masking above returns zero for these partitions.

`SECRET_LC_TRANSITION_PARTITION` is intentionally excluded from the zeroization (buffer flush) so that the Life Cycle Controller (LCC) can still perform conditional state transitions while debug intent is asserted:

- The partition is sensed and descrambled with its real key, and its tokens are broadcast to the LCC.
- Its background integrity and consistency checks run normally.
- The tokens are stored only as cSHAKE128 hashes rather than raw secrets, and the partition stays read-locked, so its raw contents are not exposed. Its hardware digest is still masked as described above — all-ones on the named digest CSR (because the partition is sensed and provisioned) and zero on the DAI read — so the real digest is not exposed.

- A secret partition's data field (as opposed to its digest field) is never readable by software regardless of this digest hardening: the secret data is broadcast only over a dedicated port and has no software read path.

### `SECRET_DIGEST_READ_LOCK`

Independently of debug intent, the Fuse Controller provides the `SECRET_DIGEST_READ_LOCK` CSR — a write-1-set (W1S) lock (a write of 0 has no effect). When set, it applies the same secret hardware-digest read masking described above (provisioned indicator on the named digest CSR, zero on the DAI read) to every secret partition that carries a hardware digest, **without** flushing the buffers or otherwise altering partition sensing. This lets software hide the secret digests on demand even when debug intent is not asserted.

This enhancement protects the secrets provisioned in the manufacturing and production states. It is an additional layer of defense and does not remove the scan-path exclusion requirements described in the [Integration Specification](CaliptraSSIntegrationSpecification.md).

---

## Notes

- **Zeroization of Secret Partitions:**
  Secret partitions, except `SECRET_LC_TRANSITION_PARTITION`, are not sensed when debug intent is asserted before Fuse Controller initialization.
- **Debug Intent and Secret Partitions:** See [Debug Intent Secret Zeroization](#debug-intent-secret-zeroization).
- **Locking Requirement:**
  After the device finishes provisioning and transitions into production, partitions that no longer require updates should be locked to prevent unauthorized modifications.
- **Further Information:**
  For more information about the conditional states, please refer to [OpenTitan open-source silicon Root of Trust (RoT) project](https://opentitan.org/book/hw/ip/lc_ctrl/doc/theory_of_operation.html).

## General Guidance

### Reset Considerations

It is important to note that values in OTP **can be corrupted** if a reset/zeroization occurs during a programming operation.
This should be of minor concern for SW, however, since all partitions except for the LIFE_CYCLE partition are being provisioned in secure and controlled environments, and not in the field.
The LIFE_CYCLE partition is the only partition that is modified in the field - but that partition is entirely owned by the life cycle controller and not by SW.

### Programming Already Programmed Regions

OTP words cannot be programmed twice, and doing so may damage the memory array.
Hence the OTP controller performs a blank check and returns an error if a write operation is issued to an already programmed location.

# Caliptra Subsystem Life Cycle Controller

It is an overview of the architecture of the Life-Cycle Controller (LCC) Module for its use in the Caliptra Subsystem. The LCC is responsible for managing the life-cycle states of the system, ensuring secure transitions between states, and enforcing security policies.

## Caliptra Subsystem, SOC Debug Architecture Interaction

**Note — sources of debug intent:** Throughout this section, "debug intent" refers to the *effective* debug-intent signal that MCI distributes across the Caliptra Subsystem, not to the physical strap alone. As described in [Effective debug intent](#effective-debug-intent), this signal is the logical OR of the physical `DEBUG_INTENT_STRAP` (captured once during the cold-boot reset window into the `SS_DEBUG_INTENT` register) and the MCU-writable `SS_DEBUG_INTENT_MCU` register (a W1S bit settable only before `SS_CONFIG_DONE_STICKY`). The strap is therefore not the only way to assert debug intent; the MCU can also assert it through `SS_DEBUG_INTENT_MCU`. The two sources also differ in how they affect the secret digest CSRs: because the physical strap suppresses fuse-macro sensing entirely (the secret partitions are never read into their buffers), their named digest CSRs always read back as zero and can never return the all-ones provisioned indicator, whereas `SS_DEBUG_INTENT_MCU` (like `SECRET_DIGEST_READ_LOCK`) masks the digests only after the partitions have already been sensed, so the CSR still reflects whether each digest field is provisioned (all-ones) or unprovisioned (zero).

Figure below shows the Debug Architecture of the Caliptra Subsystem and some important high-level signals routed towards SOC. The table in Key Components and Interfaces section shows all the signals that are available to SOC (outside of Caliptra Subsystem usage).

*Figure: Caliptra Subsystem & SOC Debug Architecture Interaction*
![](./images/LCC-SOC-View.png)
**Note:** SoC Debug Architecture of the Caliptra Subsystem with LCC; the red dashed circles highlight the newly added blocks and signals.

The figure below shows the LCC state transition and Caliptra Subsystem enhancement on LCC state transitions. It illustrates the life cycle flow of Caliptra Subsystem.

*Figure: Caliptra Subsystem Life Cycle Controller Summary*
![](./images/LCC-Summary.png)

**Note:** Caliptra Subsystem life cycle flow. This flow shows legal state transitions in life cycle controller by excluding its invalid states for simplicity.

## Caliptra Subsystem LCC State Definitions

| **Name** 	         | **Encoding** 	| **Description** |
| :--------- 	      | :--------- 	   | :--------- 	   |
| RAW                | FUSE            | This is the default state of the FUSE. During this state, no functions other than transition to TEST_UNLOCKED0 are available. The token authorizing the transition from RAW to TEST_UNLOCKED0 is a value that is secret global to all devices. This is known as the RAW_UNLOCK token. |
| TEST_LOCKED{N}     |    FUSE         | TEST_LOCKED{N} states have identical functionality to RAW state and serve as a way for the Silicon Creator to protect devices in transit. It is not possible to provision FUSE root secrets during this state. This is enforced by hardware and is implementation defined. To progress from a TEST_LOCKED state to another TEST_UNLOCKED state, a TEST_UNLOCKED token is required.|
| TEST_UNLOCKED{N}   | FUSE            | Transition from RAW state using token stored in FUSE. This state is used for manufacturing and production testing. During this state: CLTAP (chip level TAPs) is enabled; Debug functions are enabled; DFT functions are enabled. It is expected that LCC tokens will be provisioned into FUSE during these states. Once provisioned, these tokens are no longer readable by software.|
| MANUF              | FUSE            | Transition from TEST_UNLOCKED state using token stored in FUSE. This is a mutually exclusive state to PROD and PROD_END. To enter this state, MANUF_TOKEN is required. This state is used for developing provisioning and mission mode. In this state, UDS and Field Entropy FUSE partitions can be provisioned. During this state: CLTAP (chip level TAPs) is enabled; Debug functions are enabled; DFT functions are disabled |
| PROD               | FUSE            | Transition from MANUF state using token stored in FUSE. PROD is a mutually exclusive state to MANUF and PROD_END. To enter this state, PROD_TOKEN is required. This state is used both for provisioning and mission mode. During this state: CLTAP is disabled; Debug functions are disabled; DFT functions are disabled; Caliptra Subsytem can grant SoC debug unlock flow if the conditions provided in “SoC Debug Flow and Architecture for Production Mode” section are satisfied. SoC debug unlock overwrites the signals and gives the following cases: CLTAP is enabled; Debug functions are enabled based on the defined debug policy; DFT is enabled but this DFT enable is called SOC_DFT_EN, which has less capabilities than DFT_EN granted in TEST_UNLOCKED. |
| PROD_END           | FUSE            | This state is identical in functionality to PROD, except the device is never allowed to transition to RMA state. To enter this state, a PROD_END token is required. Only transition to SCRAP mode is allowed.|
| RMA                | FUSE            | Transition from TEST_UNLOCKED / PROD / MANUF using token stored in FUSE. It is not possible to reach this state from PROD_END. If the RMA transition is requested, the request must follow the asserted RMA PPD pin. Without this pin, RMA request is discarded. See `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i` in [Caliptra Subsystem Integration Specification Document](CaliptraSSIntegrationSpecification.md). When transitioning from PROD or MANUF, an RMA_UNLOCK token is required. When transitioning from TEST_UNLOCKED, no RMA_UNLOCK token is required. During this state: CLTAP is enabled; Debug functions are enabled; DFT functions are enabled |
| SCRAP              | FUSE            | Transition from any state. If the SCRAP transition is requested, the request must follow the asserted SCRAP PPD pin. Without this pin, SCRAP request is discarded. See `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i` in [Caliptra Subsystem Integration Specification Document](CaliptraSSIntegrationSpecification.md). During SCRAP state the device is completely dead. All functions, including CPU execution are disabled. The only exception is the TAP of the life cycle controller which is always accessible so that the device state can be read out. No owner consent is required to transition to SCRAP. Note also, SCRAP is meant as an EOL manufacturing state. Transition to this state is always purposeful and persistent, it is NOT part of the device’s native security countermeasure to transition to this state.|
| INVALID            | FUSE            | Invalid is any combination of FUSE values that do not fall in the categories above. It is the “default” state of life cycle when no other conditions match. Functionally, INVALID is identical to SCRAP in that no functions are allowed and no transitions are allowed. A user is not able to explicitly transition into INVALID (unlike SCRAP), instead, INVALID is meant to cover in-field corruptions, failures or active attacks.|

**Note**
- The LCC performs state transitions in a forward-only manner. It begins in the RAW state and follows the sequence: TEST_UNLOCKED and TEST_LOCKED, then MANUF, then PROD, and finally either PROD_END or RMA. After transitioning to TEST_UNLOCKED, the LCC can branch to any of the following states: MANUF, PROD, PROD_END, or RMA. However, once the LCC transitions to PROD, PROD_END, or RMA, it cannot return to the MANUF state. Additionally, note that the LCC cannot branch to RMA from PROD_END.

## DFT & DFD Life-cycle States

In addition to the decoding signals of the Life-Cycle Controller (LCC) proposed in the OpenTitan open-source silicon Root of Trust (RoT) project, we introduce new signals: SOC_DFT_EN as SOC_HW_DEBUG_EN. These signals are critical for managing the test and debug interfaces within the Caliptra Subsystem, as well as at the broader SoC level.

While this architecture document explains how the Caliptra Subsystem provides DFT and DFD mechanisms through the DFT_EN, SOC_HW_DEBUG_EN, and SOC_DFT_EN signals, it also offers greater flexibility by supporting various SoC debugging options through the broader SoC debug infrastructure. The architecture does not constrain the SoC’s flexibility with the core security states of Caliptra and LCC states.
We establish a set of clear guidelines for how the Caliptra Subsystem transitions through the unprovisioned, manufacturing, and production phases, ensuring security. However, this architecture remains flexible, offering multiple levels of debugging options in production debug mode. Level 0 is designated for debugging the Caliptra Subsystem itself, while higher levels can be interpreted and customized by the SoC designer to implement additional debugging features. For instance, if the SoC designer wishes to include extra DFT and DFD capabilities, they can utilize one of the debug levels provided during production debug mode and expand its functionality accordingly. For more details, see “SoC Debug Flow and Architecture for Production Mode” Section and “Masking Logic for Debugging Features in Production Debug Mode” Section.

The DFT_EN signal is designed to control the scan capabilities of both the Caliptra Subsystem and the SoC. When DFT_EN is set to HIGH, it enables the scan chains and other Design for Testability (DFT) features across the system, allowing for thorough testing of the chip. This signal is already provided by the existing LCC module, ensuring compatibility with current test structures. However, the SoC integrator has the flexibility to assign additional functionality to one of the debugging options provided by the debug level signals during production debug mode. For example, at the SoC level, an integrator may choose to use one of these levels to enable broader SoC DFT features, allowing for system-level testing while maintaining Caliptra's protection. To enable SoC DFT signal, SoC needs to set SOC_DFT_EN signal HIGH by using the infrastructure defined in “Masking Logic for Debugging Features in Production Debug Mode” Section. Note that SOC_DFT_EN has a different capabilities than DFT_EN signal. DFT_EN is contolled by LCC, while SOC_DFT_EN is controlled by MCI.

The SOC_HW_DEBUG_EN signal is a new addition that governs the availability of the Chip-level TAP (CLTAP). CLTAP provides a hardware debug interface at the SoC level, and it is accessible when SOC_HW_DEBUG_EN is set to HIGH. For further details on how this signal integrates with the overall system, refer to the “TAP Pin Muxing” Section of this document.

In the manufacturing phase, the Caliptra Subsystem asserts SOC_HW_DEBUG_EN high, with the signal being controlled by the LCC. In PROD mode, this signal is low. However, the SoC integrator has the flexibility to enable CLTAP during production debug mode by incorporating additional logic, such as an OR gate, to override the SOC_HW_DEBUG_EN signal, like DFT_EN. This architecture provides a mask register that allows SoC to program/configure this overriding mechanism at integration time or using MCU ROM. This allows the SoC to maintain control over hardware debug access while preserving the intended security protections in production.

*Table: LCC State and State Decoder output ports*

## LCC State and State Decoder Output Ports

| **LCC State\Decoder Output** 	| **DFT_EN** 	         | **SOC_DFT_EN** 	      | **SOC_HW_DEBUG_EN** 	|
| :--------- 			            | :--------- 	         | :--------- 	 	      | :--------- 	 	      |
| RAW 				               | Low 		            | Low 			         | Low 			         |
| TEST_LOCKED 			            | Low 		            | Low 			         | Low 			         |
| TEST_UNLOCKED 		            | High 		            | High 			         | High 			         |
| MANUF* 			               | Low 		            | TOKEN - CONDITIONED**  | High 			         |
| PROD* 			                  | Low 		            | TOKEN - CONDITIONED** | TOKEN - CONDITIONED** |
| PROD_END 			               | Low 		            | Low 			         | Low 			         |
| PROD_END* 			                | Low 		            | TOKEN - CONDITIONED** | TOKEN - CONDITIONED** |
| RMA 				               | High***	            | High 			         | High 			         |
| SCRAP 			                  | Low 		            | Low 			         | Low 			         |
| INVALID 			               | Low 		            | Low 			         | Low 			         |
| POST_TRANSITION 	            | Low 		            | Low 			         | Low 			         |

*: Caliptra can enter debug mode and update these signals even though LCC is in MANUF or PROD, PROD_END states. This case is explained in “How does Caliptra Subsystem enable manufacturing debug mode?” and “SoC Debug Flow and Architecture for Production Mode”.

**: SOC_DFT_EN and SOC_HW_DEBUG_EN can be high if Caliptra SS grants debug mode (either manufacturing or production). This case is explained in “How does Caliptra Subsystem enable manufacturing debug mode?” and “SoC Debug Flow and Architecture for Production Mode”. SOC_HW_DEBUG_EN is set high to open CLTAP and SOC_DFT_EN enables DFT by SoC design support. However, this condition also needs to go through the flow described in “SoC Debug Flow and Architecture for Production Mode”. Caliptra Subsystem state should be set to either the manufacturing mode debug unlock or Level 0 of the production debug unlock.

***: RMA state enables DFT_EN but Caliptra Core enters the debug mode when LCC enters RMA state. Thus, Caliptra Core clears UDS and Field Entropy secrets.

## TAP Pin Muxing

The LCC includes a TAP interface, which operates on its own dedicated clock and is used for injecting tokens into the LCC. Notably, the LCC TAP interface remains accessible in all life cycle states, providing a consistent entry point for test and debug operations. This TAP interface can be driven by either the TAP GPIO pins or internal chip-level wires, depending on the system's current configuration.

*Figure: Caliptra Subsystem Life Cycle Controller Summary*
![](./images/TAP-Pin-Muxing.png)
**Note:** Above figure of TAP pin muxing block diagram with a conceptual representation. SOCs may implement this in their own way

SOC logic incorporates the TAP pin muxing to provide the integration support and manage the connection between the TAP GPIO pins and the Chip-Level TAP (CLTAP). As illustrated in figure above, this muxing logic determines the source that drives the LCC TAP interface. The selection between these two sources is controlled by the SOC_HW_DEBUG_EN signal. When SOC_HW_DEBUG_EN is set to high, control is handed over to the CLTAP, allowing for chip-level debug access through the TAP GPIO pins. Conversely, when SOC_HW_DEBUG_EN is low, the TAP GPIO pins take control, enabling external access to the LCC TAP interface.

**[LCC State and State Decoder Output Ports Table](#lcc-state-and-state-decoder-output-ports)**  outlines the specific LCC states that enable the SOC_HW_DEBUG_EN signal. These states include TEST_UNLOCK, MANUF, PROD (debug unlocked version only), and RMA. In these states, the LCC allows internal chip-level debug access via CLTAP, thereby facilitating advanced debugging capabilities. This muxing approach ensures that the TAP interface is appropriately secured, and that access is granted only under specific conditions, aligning with the overall security and functional requirements of the Caliptra Subsystem.
**Note:** It is important to note that CLTAP provides access to the TAP interfaces of the LCC, MCU, or Caliptra Core. This functionality is managed by SoC logic, not by Caliptra-SS. Consequently, the SoC integration effort should ideally include an additional mux after CTAP to route the connection to one of the following: the LCC TAP, MCU TAP, or Caliptra Core TAP.

TAP pin muxing also enables routing to Caliptra TAP. This selection happens when DEBUG_INTENT_STRAP is high. This selection is done through the GPIO and indicates that Caliptra will enter debug mode if the secret tokens are provided. Caliptra Subsystem has two debug modes: manufacturing debug and production debug. Entering these debug flows are explained in the following sections:
**[How does Caliptra Subsystem enable manufacturing debug mode?](#how-does-caliptra-subsystem-enable-manufacturing-debug-mode),
[SoC Debug Flow and Architecture for Production Mode](#soc-debug-flow-and-architecture-for-production-mode) and
[Masking Logic for Debugging Features in Production Debug Mode](#masking-logic-for-debugging-features-in-production-debug-mode)**

**Note:** The Caliptra TAP can run exact flow with AXI, targeting the mailbox and SOC provides that interface to platform.

### How does Caliptra Subsystem enable manufacturing debug mode?

The following figure illustrates how Caliptra Subsystem enters the manufacturing debug mode. To enter this mode, LCC should be in MANUF state. While being in manufacturing debug mode, LCC does not change its state from MANUF to any other state. During the MANUF state, Caliptra Subsystem can enable manufacturing debug flow by following steps:

*Figure: Caliptra Subsystem Manuf Debug Life Cycle View*
![](./images/Manuf-Debug-LifeCycle.png)
**Note:** The flow diagram on the right side shows the LCC states (grey boxes) and their transitions, while the flow diagram on the left illustrates Caliptra SS’s enhancements to the LCC for the manufacturing phase. Specifically, the flow on the left depicts the routine for entering manufacturing debug mode.

#### Flow Explanation

1. **(Platform) Assert BootFSMBrk :** Temporarily halting the Caliptra HW bootfsm boot process to allow for secure operations like token injection and verification.
2. **(Platform) Assert DEBUG_INTENT_STRAP:** If Caliptra core HW samples this pin as high and sees that LCC is in MANUF mode, it prepares itself for entering debug mode. Once the DEBUG_INTENT_STRAP is detected, Caliptra HW immediately wipes out its secret assets, including the Unique Device Secret (UDS) and Field entropy, ensuring that no sensitive data remains accessible. If this Pin is not high, Caliptra continues always in non-debug mode without taking any further action listed with the following states.
3. **(Platform over TAP)** MANUF_DEBUG_UNLOCK_REQ: The system intends to be in debug mode for manufacturing services.
4. **(Platform over TAP)** Write to Boot Continue: Resuming the boot process after halting it with BootFSMBrk.
5. **ROM reads MANUF_DEBUG_UNLOCK_REQ** at optimal time for ROM and clears mailbox lock and asserts MANUF_DEBUG_UNLOCK_IN_PROGRESS.
6. **Platform over TAP requests Caliptra mailbox lock**. If lock is obtained, then platform over TAP writes to TAP mailbox to inject Token via TAP Register Write: Enabling the injection of a token through TAP and writing to a specific register.
7. **ROM Executes Hash Hashing:** Calculates the hash value of the injected token using a SHA-512 hash core. Before starting this operation.
8. **Token Comparison:** A constant-time comparison between the authentication values of injected token and the FUSE content.
9. **ROM Drives MANUF_DEBUG_UNLOCK Signal:** The ROM writes to a register that controls the MANUF_DEBUG_UNLOCK signal based on the result of the token verification.

**Note:** The manufacturing debug flow relies on the hash comparison hardness rather than an authentication check provided with an asymmetric cryptography scheme. However, the following sections show that production debug flow relies on asymmetric cryptography scheme hardness. The reason behind this choice is that the manufacturing phase is the early phase of the delivery, and this phase is entered in an authorized entity’s facility. Therefore, this architecture keeps the manufacturing phase simpler.

## Production Debug Unlock Architecture

The Caliptra Subsystem includes SoC debugger logic that supports Caliptra’s production debug mode. This debugger logic extends the capabilities of the Lifecycle Controller (LCC) by providing a production debug mode architecture that the LCC does not inherently support, except in the RMA state. This architecture manages the initiation and handling of the production debug mode separately from the LCC's lifecycle states.

The process of enabling production debug mode begins when the DEBUG_INTENT_STRAP pin is asserted high via the SoC’s GPIO. This pin signals Caliptra to start the debug mode when the LCC is in the PROD and PROD_END states. Before the debug unlock flow, the MCU reads all hashed public keys from the fuse macros and writes them to the `SS_PROD_DEBUG_UNLOCK_AUTH_PK_HASH_REG_BANK` registers. Additionally, the MCU sets the number of public keys used for production debug unlock by writing to the `SS_NUM_OF_PROD_DEBUG_UNLOCK_AUTH_PK_HASHES` register. The value `DEBUG_AUTH_PK_HASH_REG_BANK_OFFSET` represents an address offset, while `NUM_OF_DEBUG_AUTH_PK_HASHES` defines how many public keys are available for reading. These two values establish the debug policy depth for different debugging levels.

### Overview of Debug Unlock Initiation

The process begins when the platform sets three conditions:

- The `DEBUG_INTENT` field in the `SS_DEBUG_INTENT` register.
- The `PROD_DEBUG_UNLOCK_REQ` bit in the `SS_DBG_MANUF_SERVICE_REG_REQ` register.
- The `CPTRA_BOOT_GO` allows Caliptra Core to continue its execution.
On reset, the Caliptra ROM checks these two signals. If both are asserted, the ROM begins the production debug unlock process.
Upon detecting a valid debug intent:
- Caliptra hardware erases its secret assets, including the Unique Device Secret (UDS) and Field Entropy, before exposing any debug interfaces, ensuring sensitive data is irreversibly destroyed.
- Caliptra ROM sets the `TAP_MAILBOX_AVAILABLE` and `PROD_DBG_UNLOCK_IN_PROGRESS` bits in the `SS_DBG_MANUF_SERVICE_REG_RSP` register.

**Note:** Similar to the manufacturing debug flow, BootFSMBrk must be asserted to halt Caliptra ROM execution. Otherwise, the ROM may advance past the debug request before `PROD_DEBUG_UNLOCK_REQ` is populated. BootFSMBrk is a prerequisite for entering the debug flow ONLY if Caliptra core ROM needs to be debugged; for run-time injection of prod debug unlock token, setting BootFSMBrk is not required.

### Secure Debug Unlock Protocol

- The production debug unlock flow uses a challenge-response authentication model involving public key verification and hybrid cryptography (ECC and MLDSA). The flow includes the following steps:
  - AUTH_DEBUG_UNLOCK_REQ Command: Caliptra ROM polls the Mailbox interface, awaiting an `AUTH_DEBUG_UNLOCK_REQ` from the platform.
  - The request payload includes:
  | Field          | Size (bytes) | Description              |
  |----------------|--------------|--------------------------|
  | Length         | 4            | Must be 2 DWORDs.        |
  | Unlock Level   | 1            | Requested unlock level.  |
  | Reserved       | 3            | Reserved.                |
- If the payload is invalid, Caliptra ROM:
  - Sets the `PROD_DBG_UNLOCK_FAIL` bit.
  - Clears the `PROD_DBG_UNLOCK_IN_PROGRESS` bit.
  - Exits the debug unlock process.
- Upon successful initial validation, Caliptra ROM sends back an `AUTH_DEBUG_UNLOCK_CHALLENGE` payload:

  | Field                  | Size (bytes) | Description              |
  |------------------------|--------------|--------------------------|
  | Length                 | 4            | Should be 21 DWORDs.     |
  | Unique Device Identifier | 32         | Caliptra device identifier. |
  | Challenge              | 48           | Randomly generated nonce. |

- The platform signs the challenge data and sends an `AUTH_DEBUG_UNLOCK_TOKEN`:

  | Field                  | Size (bytes) | Description              |
  |------------------------|--------------|--------------------------|
  | Length                 | 4            | Should be 0x753 DWORDs.  |
  | Unique Device Identifier | 32         | Echoed from challenge.   |
  | Unlock Level           | 1            | Echoed from initial request. |
  | Reserved               | 3            | Reserved.                |
  | Challenge              | 48           | Echoed from challenge.   |
  | ECC Public Key         | 96           | P-384 public key.        |
  | MLDSA Public Key       | 2592         | MLDSA-87 public key.     |
  | ECC Signature          | 96           | Signature of challenge message. |
  | MLDSA Signature        | 4628         | Signature of challenge message. |

- Finally, Caliptra ROM reads the expected SHA2-384 public key hash from the corresponding register by using the following equation:
  - SS_PROD_DEBUG_UNLOCK_AUTH_PK_HASH_REG_BANK_OFFSET + ((Unlock Level - 1) * 48 bytes)
- If hash of `AUTH_DEBUG_UNLOCK_CHALLENGE`'s MLDSA and ECC public keys match with the read value from `SS_PROD_DEBUG_UNLOCK_AUTH_PK_HASH_REG_BANK_OFFSET`, ROM uses these MLDSA and ECC public keys to perform the authentication.
- Upon successful validation:
  - Sets the `PROD_DBG_UNLOCK_SUCCESS` bit.
  - Writes the `CALIPTRA_SS_SOC_DEBUG_UNLOCK_LEVEL` register granted debug level with a one-hot encoding result (1 << (Unlock Level - 1)).
  - Clears the `TAP_MAILBOX_AVAILABLE` bit.
  - Clears the `PROD_DBG_UNLOCK_IN_PROGRESS` bit.
  - Exits the debug unlock process.

**Granting Production Debug Mode:**
- If authentication succeeds, Caliptra ROM does not immediately grant full production debug mode. Instead, the ROM sets the appropriate **"debug level"** signal, which corresponds to the type of debug access being requested.
- Caliptra ROM writes CALIPTRA_SS_SOC_DEBUG_UNLOCK_LEVEL register, which will be wired to the specific debug enable signal. This signal is part of an N-wide signal that is mapped to the payload encoding received during the debug request. N is defined by NUM_OF_DEBUG_AUTH_PK_HASHES. The default version of N is 8. The payload encoding can either be one-hot encoded or a general encoded format, and this signal is passed to the SoC to allow it to make the final decision about the level of debug access that should be granted. In Caliptra’s subsystem-specific implementation, the logic is configured to handle one-hot encoding for these 8 bits. The level 0 bit is routed to both Caliptra and the MCU TAP interface, allowing them to unlock based on this level of debug access. This granular approach ensures that the system can selectively unlock different levels of debugging capability, depending on the payload and the authorization level provided by the debugger.

**Granting Production Debug Mode with Caliptra Runtime FW:**
Although the flow above describes ROM-based authentication, the same challenge–response mechanism may be executed by Caliptra Runtime Firmware. In this case, RT FW performs the challenge-response authentication steps via mailbox commands, which will be used to update the debug unlock level. **The DEBUG_INTENT_STRAP must still be asserted high before Caliptra subsystem is out of reset.** This ensures that even RT-based debug enablement remains gated by hardware intent and cannot be triggered purely through software.

## Masking Logic for Debugging Features in Production Debug Mode (MCI)

In the production debug mode, the SoC can enable certain debugging features—such as DFT_EN and SOC_HW_DEBUG_EN—using a masking mechanism implemented within the Manufacturer Control Interface (MCI). This masking infrastructure allows the SoC to selectively control debug features that are normally gated by Caliptra’s internal signals. The masking logic functions as a set of registers, implemented in the MCI, that can be written by the SoC to override or enable specific debugging functionalities in production debug mode.
The masking registers in the MCI act as an OR gate with the existing debug signals. For instance, if DFT_EN is controlled by Caliptra, the SoC can assert the corresponding mask register to enable Design for Test (DFT) capabilities in the SoC, even if Caliptra has not explicitly enabled it. Similarly, the SOC_HW_DEBUG_EN signal can be masked through the MCI registers, giving the SoC the flexibility to unlock TAP interfaces and provide the required debugging in production.

*Figure: Caliptra Subsystem Infrastructure for SOC flexibility to override various debug signals*
![](./images/SOC-Debug-Unlock-Qual.png)

This mechanism is only authorized when both the LCC and Caliptra core are in the PROD state and operating in production debug mode. The masking logic ensures that these features are enabled securely, in line with the production debug flow described in the "SoC Debug Flow and Architecture for Production Mode" section. By leveraging the MCI’s masking infrastructure, the SoC integrator has greater flexibility to implement custom debugging options during production without compromising the security framework established by Caliptra.

**Note: Unlike the production state, the manufacturing state supports only a single debug level. Although it uses the same masking register to override DFT_EN, only the register’s least significant bit is used in manufacturing debug mode.

## LCC Interpretation for Caliptra “Core” Security States

Caliptra Core has five security states as given with the figure below (Copied from Caliptra core specification). Three of these states enable debugging with different features, while two of these states are in non-debug mode. Caliptra Subsystem implements gasket logic to translate the LCC states to Caliptra “Core” security states.

*Figure: Caliptra Core Security States*
![](https://github.com/chipsalliance/Caliptra/blob/main/doc/images/Caliptra_security_states.png)

This translation is essential for ensuring that the system behaves correctly according to its current lifecycle stage, whether it is in a development phase, production, or end-of-life states.
The LCC provides specific decoding signals—DFT_EN, SOC_DFT_EN, SOC_HW_DEBUG_EN—that accommodates the debug capabilities and security states of the Caliptra Core. Depending on the values of these signals, the Caliptra Core transitions between different security states as follows:

**Non-Debug Mode:** This state is enforced when the LCC is in RAW, TEST_LOCKED, SCRAP, INVALID, or POST_TRANSITION states. In these states, the DFT_EN, SOC_DFT_EN, SOC_HW_DEBUG_EN signals are all low, ensuring that no debug functionality is available. Caliptra remains in a secure, non-debug state, with no access to debugging interfaces.

**Unprovisioned Debug Mode:** When the LCC is in the TEST_UNLOCKED state, the DFT_EN, SOC_DFT_EN, SOC_HW_DEBUG_EN signals are all set high, enabling debug functionality. In this mode, the Caliptra Core allows extensive debugging capabilities, which is typically used during early development and bring-up phases.

**Manufacturing Non-Debug Mode:** This state occurs when the LCC is in the MANUF state, with SOC_HW_DEBUG_EN high and DFT_EN and  SOC_DFT_EN low. In this state, the secrets have been programmed into the system, and the Caliptra can generate CSR (Certificate Signing Request) upon request. However, it remains in a secure, non-debug mode to prevent reading secrets through the debugging interfaces.

**Manufacturing Debug Mode:** Also occurring in the MANUF state, this mode is enabled when SOC_HW_DEBUG_EN is high. Here, the Caliptra Core provides debugging capabilities while maintaining security measures suitable for manufacturing environments. In this state, DFT_EN is low. However, SOC_DFT_EN can be set high if LSB of `MCI_REG_SOC_DFT_EN_0` is set to high in MANUF debug state [MCI-LCC-Signal-Masking](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSHardwareSpecification.md#masking-logic-for-debugging-features-in-production-debug-mode-mci).

**Production Non-Debug Mode:** This state is active when the LCC is in the PROD or PROD_END states, with all debug signals (DFT_EN, SOC_HW_DEBUG_EN) set to low. The Caliptra Core operates in a secure mode with no debug access, suitable for fully deployed production environments.

**Production Debug Mode:** This state is active when the LCC is in the PROD or PROD_END states, with debug DFT_EN, SOC_HW_DEBUG_EN set to low. Caliptra Core provides debugging capabilities while maintaining security measures suitable for manufacturing environments. However, SOC_DFT_EN and SOC_HW_DEBUG_EN can be set high with MCI masking registers [MCI-LCC-Signal-Masking](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSHardwareSpecification.md#masking-logic-for-debugging-features-in-production-debug-mode-mci).

**Production Debug Mode in RMA:** In the RMA state, all debug signals are set high, allowing full debugging access. This state is typically used for end-of-life scenarios where detailed inspection of the system's operation is required.

The table below summarizes the relationship between the LCC state, the decoder output signals, and the resulting Caliptra “Core” security state:

*Table: LCC state translation to Caliptra "Core" security states*

| **LCC State vs Decoder Output** 	| **DFT_EN** 	| **SOC_DFT_EN** 	| **SOC_HW_DEBUG_EN**   | **Caliptra “Core” Security States**  |
| :--------- 	      			      | :--------- 	| :--------- 	   | :--------- 	         | :---------                           |
| RAW 					               | Low 		   | Low 		      | Low 			         | Prod Non-Debug                            |
| TEST_LOCKED 				            | Low 		   | Low 		      | Low 			         | Prod Non-Debug                            |
| TEST_UNLOCKED  			            | High  	      | High  	         | High	 		         | Unprovisioned Debug                  |
| MANUF 				                  | Low 		   | Low 		      | High 			         | Manuf Non-Debug                      |
| MANUF*                    | Low      | High**          | High             | Manuf Debug                          |
| PROD 					               | Low 		   | Low 		      | Low 			         | Prod Non-Debug                       |
| PROD* 				                  | Low 	      | High**          | High** 		         | Prod Debug                           |
| PROD_END 				               | Low 		   | Low 		      | Low 			         | Prod Non-Debug                       |
| PROD_END* 				                  | Low 	      | High**          | High** 		         | Prod Debug                           |
| RMA 					               | High 		   | High 		      | High 			         | Prod Debug                           |
| SCRAP 				                  | Low 		   | Low 		      | Low 			         |Prod Non-Debug                            |
| INVALID 				               | Low 		   | Low 		      | Low 			         | Prod Non-Debug                            |

**Note:** In RAW, TEST_LOCKED, SCRAP and INVALID states, Caliptra “Core” is not brought out of reset.
*: These states are Caliptra SS’s extension to LCC. Although the LCC is in either MANUF or PROD, PROD_END states, Caliptra core can grant debug mode through the logics explained in “How does Caliptra Subsystem enable manufacturing debug mode?” and “SoC Debug Flow and Architecture for Production Mode”.
**: SOC_HW_DEBUG_EN and DFT_EN can be overridden by SoC support in debug mode of MANUF and PROD, PROD_END states.

## Exception: Non-Volatile Debugging Infrastructure and Initial RAW State Operations

The Caliptra Subsystem features a non-volatile debugging infrastructure that allows the SoC integrator to utilize a dedicated SRAM for early-stage debugging during the VolatileUnlock state. This SRAM provides a means to store executable content for the MCU, enabling early manufacturing debug operations.

It is important to note that the VolatileUnlock state is not a standard LCC state but rather a temporary state. Unlike other LCC states, the LCC can transition to this state without requiring a power cycle, provided the necessary global VolatileUnlock token is passed. This token is unique in that it is not stored in the FUSE partition but is instead a global netlist secret.

Once in the VolatileUnlock state, the MCU can execute instructions stored in the SRAM, which can be initialized through a backdoor mechanism. This capability allows for basic FUSE tests and calibration operations during early debugging. However, the VolatileUnlock state is inherently unstable and temporary—if a reset is applied or the Caliptra Subsystem undergoes a power cycle, the LCC will return to the RAW state.

## LCC RAW Unlock Token Generation & Setting

The *hashed* RAW unlock token is stored as a netlist constant. Its value is determined by the
`cptra_ss_raw_unlock_token_hashed_i` input of `caliptra_ss_top`. Every integrator must set the
hashed token to a unique value. `tools/scripts/lc_ctrl_script/gen_lc_ctrl_token.py` can be used to
generate the hashed token. The *unhashed* RAW unlock token is a secret that must be obtained from
a cryptographically secure random number generator. The aforementioned tool accepts an unhashed
token as input or, if omitted, generates an unhashed token using Python's `secrets` module.

The *hashed* RAW unlock token must be applied to the `cptra_ss_raw_unlock_token_hashed_i` input of
`caliptra_ss_top`. It's also required in SW that performs a *volatile* RAW unlock.

The *unhashed* RAW unlock token is required in SW that performs a *non-volatile* RAW unlock.

## SOC LCC Interface usage & requirements

The interaction between the SoC and the LCC within the Caliptra Subsystem is pivotal for maintaining the security and functionality of the overall system. This section outlines the specific usage and requirements for interfacing with the LCC from the SoC perspective.

**SOC_HW_DEBUG_EN Utilization:** The SOC_HW_DEBUG_EN signal plays a crucial role in controlling access to the Chip-Level TAP (CLTAP). When SOC_HW_DEBUG_EN is asserted high, it enables the exposure of registers to the TAP interface that are deemed secure for access during debugging. This is particularly important when CLTAP is open, as it allows authorized debugging operations while ensuring that sensitive or secure information remains protected.

**LCC Outputs for Security/Debug Purposes:** Beyond the primary debug controls, all other LCC outputs, as listed in the signal table below, are available for use by the SoC for any security or debugging purposes. These outputs provide the SoC with additional control signals that can be leveraged to enhance system security, monitor debug operations, or implement custom security features.

**Integration with Clock/Voltage Monitoring Logic:** If the SoC includes clock or voltage monitoring logic, it is recommended that these components be connected to the LCC's escalation interface. By integrating with the LCC, the SoC can ensure that any detected anomalies, such as voltage fluctuations or clock inconsistencies, trigger appropriate secure transitions as defined in [this document](https://opentitan.org/book/hw/ip/lc_ctrl/doc/theory_of_operation.html). This connection enhances the overall security posture by enabling the LCC to respond dynamically to potential threats or system irregularities.

These requirements ensure that the SoC and LCC work in tandem to maintain a secure environment, particularly during debugging and system monitoring. By adhering to these guidelines, the SoC can leverage the LCC’s capabilities to protect sensitive operations and enforce security policies across the system.

## LCC Module: Summarized Theory of operation

The LCC is designed to handle the various life-cycle states of the device, from initial provisioning through manufacturing to production and eventual decommissioning (RMA). It provides mechanisms for state transitions, secure key management, and debug control, ensuring that the device operates securely throughout its lifecycle. For more information, please refer to the [Life-cycle controller documentation](https://opentitan.org/book/hw/ip/lc_ctrl/doc/theory_of_operation.html). While the LCC is reused from OpenTitan, Caliptra Subsystem’s security & debug architecture has some differences. Therefore, Subsystem implements the functions required to meet Caliptra specific requirements.

LCC has the same power up sequence as described in Life cycle controller documentation of [OpenTitan open-source silicon Root of Trust (RoT) project](https://opentitan.org/book/hw/ip/lc_ctrl/doc/theory_of_operation.html). After completing the power up sequence, the LCC enters the normal operation routine. During this phase, its output remains static unless specifically requested to change. The LCC accepts life-cycle transition change requests from its TAP interface (TAP Pin Muxing). There are two types of state transitions: (i) unconditional transitions and (ii) conditional transitions.

For unconditional transitions, the LCC advances the state by requesting an FUSE update to the FUSE controller. Once the programming is confirmed, the life cycle controller reports a success to the requesting agent and waits for the device to reboot.

For conditional transitions, the LCC can also branch different states (TEST_UNLOCK, MANUF, PROD, PROD_EN, RMA) based on the received token through the TAP interface and compared the received tokens against the ones stored in FUSE . This branching is called conditional transitions. For more information about the conditional states, please refer to [OpenTitan open-source silicon Root of Trust (RoT) project](https://opentitan.org/book/hw/ip/lc_ctrl/doc/theory_of_operation.html).

**Notes:**
- Some tokens are hardcoded design constants (specifically for RAW to TEST_UNLOCK), while others are stored in FUSE.
- Conditional transitions will only be allowed if the FUSE partition holding the corresponding token has been provisioned and locked.
- For transition counter limits and token hashing mechanism, please refer to OpenTitan open-source silicon Root of Trust (RoT) project  [1].
- The LCC enters the post transition handling routine after completing conditional and unconditional transitions. During this routine, the LCC disables all of its decoded outputs and puts the system in an inert state.

# Manufacturer Control Unit (MCU)

MCU is an instance of VeeR EL2 core. The following features are enabled on MCU - iCache, dedicated DCCM, AXI interfaces with seperate AXI USER ID to ROM and MCI, bit manipulation extensions that we have for Caliptra core (Zba, Zbb, Zbc, Zbs) and PMP + SMEPMP with max PMP entries. Please see Caliptra subsystem integration spec for the configuration options available at subsystem level.

If the MCU VeeR instance must be regenerated with new configuration, a shell script is available in the Caliptra Subsystem repository. The script is located at `tools/scripts/veer_build_command.sh`.

# Manufacturer Control Interface (MCI)

## Overview

The Manufacturer Control Interface (MCI) is a critical hardware block designed to supplement the Manufacturer Control Unit (MCU) within a System on Chip (SoC). The primary functions of the MCI include providing an SRAM bank, facilitating restricted communication through a mailbox from external entities, and managing a bank of Control/Status Registers (CSRs). Additionally, the MCI incorporates a Watchdog Timer and a Boot Sequencing Finite State Machine (FSM) to manage timing and control during the SoC boot sequence after power application. This boot sequence encompasses reset deassertion, initialization of the Fuse Controller, initialization of the Lifecycle Controller, and enabling the JTAG block for debugging and manufacturing processes.

The following diagram illustrates the internal components of the MCI.
![](images/MCI-Integ-Block-Diagram.png)

## MCI Feature Descriptions

### Control/Status Registers (CSRs)

The Control/Status Registers (CSRs) within the MCI are designed to provide critical control and status monitoring functions for the SoC. These registers include configuration settings, status indicators, and control bits that allow communication and management of the various operations of the MCI. The CSR bank is accessible via the AXI interface and is mapped into the memory space to facilitate straightforward access and manipulation.

[MCI Reg Spec](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top.mci_reg)

#### MCI CSR Access Restrictions

Certain registers within the CSR bank have write access restrictions based off of:

1. AXI User
2. Lock bits (SS_CONFIG_DONE, CAP_LOCK, etc.)

The privileged users for the MCI CSRs are:

1. MCU
2. MCI SOC Config User (MSCU)
3. MCU SRAM Config User (MSRCU)

All of these AXI Users come from straps and are not modifiable by SW. MCU is given the highest level of access and is expected to configure MCI registers and lock the configuration with various SS_CONFIG_DONE and LOCK bits. It also has access to certain functionality like timers that are needed by the SOC but are critical for MCU functionality.

The MSCU is meant as a secondary config agent if the MCU is unable to configure MCI. Example when in the no ROM config it is expected the MSCU can configure and lock down the MCI configuration. MSCU can be **disabled** by setting the strap to 0x0. For debug the MSCU strap can be set to all 1s meaning every access will give this level of privilege.
The MCRCU populates the MCU FW update in MCU SRAM. There are a few registers within the MCI register bank it has special access to for facilitating the FW update.
The registers can be split up into a few different categories:

| **Write restrictions**     | **Description**     |
| :---------     | :---------|
| MCU Only        | These registers are only meant for MCU to have access. There is no reason for SOC or the MCI SOC Config User to access the. Example is the MTIMER|
| MCU or MSCU      |  Access restricted to trusted agents but not locked. Example:RESET_REQUEST for MCU. |
| MCU or MSRCU      |  Access restricted to trusted agents but not locked. Example:RESET_REASON for MCU. |
| MCU or MSCU and CONFIG locked      | Locked configuration by MCU ROM/MSCU and configured after each warm reset |
| Sticky MCU or MSCU and CONFIG locked      | Locked configuration by MCU ROM/MSCU and configured after each cold reset |
| Locked by SS_CONFIG_DONE_STICKY        | Configuration once per cold reset. |
| Locked by SS_CONFIG_DONE        | Configuration once per warm reset. |
| MCU or MSCU until CAP_LOCK       | Configured by a trusted agent to show HW/FW capabilities then locked until next warm reset |
| MBOX_USER_LOCK       |  Mailbox-specific configuration locked by its own LOCK bit. Configured afer each warm reset.       |

### MCI Straps

All MCI straps shall be static before mci_rst_b is deasserted. Some straps have further restrictions as described below.

MCI has the following types of straps:

| **Strap Type**     | **Sampled or Direct Use**|**Description**     |
| :---------     | :---------| :---------|
| **Non-configurable Direct** |Direct  | Used directly by MCI and not sampled at all. These shall be constant non-configurable inputs to CSS/MCI. Inside MCI these are not overridable by SW.|
| **Non-configurable Sampled** | Sampled*  | Sampled once per cold boot and not overridable by SW |
| **Configurable Sampled** | Sampled**  | Sampled once per warm boot and SW can override via MCI Register Bank until SS_CONFIG_DONE is set.|

*NOTE: Strap sampling occurs when mci_rst_b is deasserted and is typically performed once per cold boot. This process is controlled by the SS_CONFIG_DONE_STICKY register; when set, sampling is skipped. If a warm reset happens before SS_CONFIG_DONE_STICKY is set, the straps will be sampled again, although this is not the usual behavior.

**NOTE: Strap sampling occurs when mci_rst_b is deasserted.

| **Strap Name**     | **Strap Type**|**Description**     |
| :---------     | :---------| :---------|
|`strap_mcu_lsu_axi_user`|Non-configurable Direct|MCU Load Store Unit AXI User. Given Special Access within MCI. |
|`strap_mcu_ifu_axi_user`|Non-configurable Direct|MCU Instruction Fetch Unit AXI User. given special access within MCI.|
|`strap_mcu_sram_config_axi_user`|Non-configurable Direct|MCU SRAM Config agent who is given special access to MCU SRAM Execution region to load FW image. Typically set to Caliptra's AXI User.|
|`strap_mci_soc_config_axi_user`|Non-configurable Direct|MCI SOC Config User (MSCU). AXI agent with MCI configuration access. |
|`strap_mcu_reset_vector`|Configurable Sampled|Default MCU reset vector.|
|`ss_debug_intent`|Non-configurable Sampled| Provides some debug access to MCI. Shows the intent to put the part in a debug-unlocked state. This strap is not writable by SW via AXI, and it is read-only over DMI. Debug intent can additionally be asserted by the MCU through the AXI-writable `SS_DEBUG_INTENT_MCU` register (W1S, settable only before `SS_CONFIG_DONE_STICKY`); that register is OR'd with this strap to form the effective debug intent.|

### Subsystem Boot Finite State Machine (CSS-BootFSM)

The Boot Sequencer FSM is responsible for the orderly and controlled boot process of the Caliptra Subsystem. This state machine ensures that all necessary initialization steps are completed in the correct sequence after power application. The boot sequence includes MCU and Caliptra Reset deassertions, Fuse Controller Initialization, and Lifecycle Controller Initialization.

The following boot flow explains the Caliptra subsystem bootFSM sequence.

**Note:** SOC may have other HW FSM steps that were done before Caliptra (CSS) is brought out of reset such as locking a PLL or calibrating a CRO, setting up GPIOs, test logic bring up etc. using SOC HW FSM.

1. SOC asserts Caliptra SS powergood and desserts Caliptra SS reset to MCI

   a. SOC may choose to connect the same signals to the AXI fabric or bring it out of reset using a different signals. But the requirement is that before MCU is out of reset, fabric should be operational.

2. CSS-BootFSM will sample straps in MCI and will drive its outputs to reset defaults.

   c. **Note:** In allowed LCC states, MCU TAP will be available when MCI is brought out of reset. Uncore registers in MCI will be available, but Core registers within MCU will only be available when MCU reset is deasserted.

3. CSS-BootFSM will go through Caliptra Subsystem Fuse controller (CSS FC) Init Sequence Init Sequence/handshakes
4. CSS-BootFSM will go through Caliptra Subsystem Life Cycle Controller (CSS LCC) Init Sequence/handshakes

   a. **SOC Note:** Note that LCC shall start on an SOC generated internal clock to prevent clock stretch attacks

   b. **SOC Note:** If the life cycle state is in RAW, TEST* or RMA, and if TRANSITION_CTRL.EXT_CLOCK_EN is set to one, the CLK_BYP_REQ signal is asserted in order to switch the main system clock to an external clock signal. This functionality is needed in certain life cycle states where the SOC internal clock source may not be fully calibrated yet, since the FUSE macro requires a stable clock frequency in order to reliably program the fuse array. Note that the TRANSITION_CTRL.EXT_CLOCK_EN register can only be set to one if the transition interface has been claimed via the CLAIM_TRANSITION_IF mutex. This function is not available in production life cycle states.

5. If MCU-No-ROM-Config strap is not set, then CSS-BootFSM will bring MCU out of reset and MCU ROM will start executing.

   a. **Note:** MCU ROM may be used by some SOCs for doing additional SOC specific initializations.An example of such a SoC construction is MCI, MCU, CSS Fabric are running on external clock initially. MCU brings up PLL, some GPIO peripherals, does I3C init sequence etc and then performs clock switch to internal PLL clock domain so that the fabric is running on the internal clock domain before secrets are read on it from the fuse controller.

   b. USB AXI filtering configuration must follow the [configuration and locking requirements](CaliptraSSIntegrationSpecification.md#axi-user-filtering).

   c. MCU ROM must configure MCI `HW_CAPABILITIES.STREAMING_BOOT_SELECT` for the intended streaming boot interface before setting `CAP_LOCK` and before writing `CPTRA_BOOT_GO.go`. Select I3C for I3C or AXI streaming boot and USB for USB streaming boot. `CAP_LOCK` makes `HW_CAPABILITIES` read-only until the next warm reset. Caliptra captures the selected recovery base address when it latches its subsystem straps; see [Recovery Interface Base Address Straps](CaliptraSSIntegrationSpecification.md#recovery-interface-base-address-straps) for address assignment, strap connections, and the external block and signal-muxing requirements for AXI streaming boot.

6. If MCU-No-ROM-Config is not set, MCU ROM will bring Caliptra out of reset by writing a MCI register (CPTRA_BOOT_GO)
7. If MCU-No-ROM-Config is set, CSS-BootFSM waits for a Caliptra GO write from SOC to bring Caliptra out of reset.

   a. **Note:** MCU Reset Vector will be strapped to the MCU SRAM executable location at integration time.

   b. **Note:** MCI will allow "MCI SOC CONFIG" AXI User to configure MCI registers MCU typically configures. The trusted SOC configuration agent must perform the streaming boot interface selection described in step 5 before setting `CAP_LOCK` and before writing `CPTRA_BOOT_GO.go`.

   b. **Note:** MCI will allow any AXI User to write into SRAM if the LCC & debug state allows. SOC will have flexibility to implement desired logic to write to MCU SRAM to skip MCU ROM and a register bit to bring MCU out of reset. MCU will start executing from the reset vector that was strapped which enables the first fetch vector to access MCI SRAM
8. Caliptra reset (cptra_rst_b) is deasserted.
9. Caliptra BootFSM will go through its own boot flow as documented in Caliptra spec, reads secret fuses and sets “ready_for_fuses” to MCI.

   **Note:** In MCU-NO-ROM-CONFIG, steps 11 through 14 & steps 16 through 18 are done by a SOC entity. Otherwise, MCU ROM will do the below steps.

10. MCU ROM will be polling for this indication
11. MCU ROM will now read FC’s SW partition for all the required fuses including its own and also write Caliptra fuses. Note that only non-secret fuses are accessible for MCU ROM by fuse controller construction.
    a. Note: All fuses will be zero if FC is not programmed
12. MCU ROM will also write owner_pk_hash register (and any other additional pre-ROM configuration writes here)
13. MCU ROM will do a fuse_write_done write to Caliptra
14. Caliptra ROM starts to execute from here on.
15. Once Caliptra populates MCU SRAM, it will set FW_EXEC_CTL[2] which will trigger a reset request to MCU. MCU either needs to enable interrupts or poll on the appropriate bit to detect that Caliptra has requested a reset.
16. CSS-BootFSM waits for MCU to request the reset. Then CSS-BootFSM will do a halt req/ack handshake with MCU and assert the MCU reset after the MCU reports that it has successfully halted.
17. MCU ROM will read the reset reason in the MCI and execute from MCU SRAM

The diagram below shows the MCI boot FSM in normal functional operation (`scan_mode == 0`). Circles name the encoded states; state actions are listed below. Edge labels name signals unless marked with `*`, which identifies a descriptive label or condition rather than a signal. 

```mermaid
---
config:
  theme: base
  themeCSS: ".edgeLabel { font-family: Arial, sans-serif; } .flowchart-link { stroke-width: 2.5px; }"
  themeVariables:
    fontFamily: Arial, sans-serif
    fontSize: 20px
    lineColor: "#17647f"
    edgeLabelBackground: "#ffffff"
  block:
    padding: 16
---
block-beta
    columns 9
    %% Fixed-size labels keep every encoded-state circle the same size.
    space:3 RESET_EVENT((" ")) space:5
    space:3 BOOT_IDLE(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_IDLE</div>")) space:5
    space BOOT_RST_MCU(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_<br/>RST_MCU</div>")) space:3 BOOT_OTP_FC(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_OTP_FC</div>")) space:3
    BOOT_WAIT_MCU_HALTED(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_WAIT_<br/>MCU_HALTED</div>")) space:5 BOOT_LCC(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_LCC</div>")) space:2
    BOOT_HALT_MCU(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_<br/>HALT_MCU</div>")) space:2 SPACING["<div style='width:236px;height:196px'></div>"] space:2 BOOT_BREAKPOINT_CHECK(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_<br/>BREAKPOINT_<br/>CHECK</div>")) space:2
    BOOT_WAIT_MCU_RST_REQ(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_WAIT_<br/>MCU_RST_REQ</div>")) space:5 BOOT_BREAKPOINT(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_<br/>BREAKPOINT</div>")) space ROM_SELECT((" "))
    space BOOT_CPTRA(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_CPTRA</div>")) space:3 BOOT_MCU(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_MCU</div>")) space:3
    space:3 BOOT_WAIT_CPTRA_GO(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_WAIT_<br/>CPTRA_GO</div>")) space:4 NO_ROM_CORNER((" "))
    space:2 BAD_VALUE((" ")) space BOOT_ERROR(("<div style='width:156px;height:88px;display:flex;align-items:center;justify-content:center'>BOOT_ERROR</div>")) space:4

    RESET_EVENT -- "Warm / power-good reset*" --> BOOT_IDLE
    BOOT_IDLE -- "!warm_reset" --> BOOT_OTP_FC
    BOOT_OTP_FC -- "fc_opt_done" --> BOOT_LCC
    BOOT_LCC -- "lc_done" --> BOOT_BREAKPOINT_CHECK
    BOOT_BREAKPOINT_CHECK -- "mci_boot_seq_brkpoint" --> BOOT_BREAKPOINT
    BOOT_BREAKPOINT_CHECK -- "!mci_boot_seq_brkpoint" --> ROM_SELECT
    BOOT_BREAKPOINT -- "mci_bootfsm_go" --> ROM_SELECT
    ROM_SELECT -- "!mcu_no_rom_config" --> BOOT_MCU
    ROM_SELECT -- "mcu_no_rom_config" --- NO_ROM_CORNER
    NO_ROM_CORNER --> BOOT_WAIT_CPTRA_GO
    BOOT_MCU -- "!from_mcu_reset*" --> BOOT_WAIT_CPTRA_GO
    BOOT_MCU -- "from_mcu_reset*" --> BOOT_WAIT_MCU_RST_REQ
    BOOT_WAIT_CPTRA_GO -- "caliptra_boot_go" --> BOOT_CPTRA
    BOOT_CPTRA --> BOOT_WAIT_MCU_RST_REQ
    BOOT_WAIT_MCU_RST_REQ -- "mcu_rst_req" --> BOOT_HALT_MCU
    BOOT_HALT_MCU -- "mcu_cpu_halt_ack_i" --> BOOT_WAIT_MCU_HALTED
    BOOT_WAIT_MCU_HALTED -- "mcu_cpu_halt_status_i" --> BOOT_RST_MCU
    BOOT_RST_MCU -- "reset_ready*" --> BOOT_MCU
    BAD_VALUE -- "Bad FSM register value*" --> BOOT_ERROR

    classDef normal fill:#17647f,stroke:#17647f,color:#fff,font-family:Arial
    classDef error fill:#8b3030,stroke:#642222,color:#fff,font-family:Arial
    classDef entry fill:none,stroke:none
    classDef junction fill:#17647f,stroke:#17647f
    class BOOT_IDLE,BOOT_OTP_FC,BOOT_LCC,BOOT_BREAKPOINT_CHECK,BOOT_BREAKPOINT,BOOT_MCU,BOOT_WAIT_CPTRA_GO,BOOT_CPTRA,BOOT_WAIT_MCU_RST_REQ,BOOT_HALT_MCU,BOOT_WAIT_MCU_HALTED,BOOT_RST_MCU normal
    class BOOT_ERROR error
    class RESET_EVENT,BAD_VALUE,SPACING entry
    class ROM_SELECT,NO_ROM_CORNER junction
```

The reset-entry arrow applies to every state, including BOOT\_ERROR. `mci_pwrgood = 0` asynchronously resets the FSM to BOOT\_IDLE; `warm_reset` returns it to BOOT\_IDLE on a clock edge.

| State | Output actions |
| --- | --- |
| `BOOT_IDLE` | `cptra_ss_rst_b_o = 0`, `mcu_rst_b = 0`, `cptra_rst_b = 0` |
| `BOOT_OTP_FC` | `fc_opt_init = 1`, `cptra_ss_rst_b_o = 1` |
| `BOOT_LCC` | `lc_init = 1` |
| `BOOT_BREAKPOINT_CHECK` | None |
| `BOOT_BREAKPOINT` | None |
| `BOOT_MCU` | `mcu_rst_b = 1` |
| `BOOT_WAIT_CPTRA_GO` | None |
| `BOOT_CPTRA` | `cptra_rst_b = 1` |
| `BOOT_WAIT_MCU_RST_REQ` | None |
| `BOOT_HALT_MCU` | `mcu_cpu_halt_req_o = 1` |
| `BOOT_WAIT_MCU_HALTED` | None |
| `BOOT_RST_MCU` | `mcu_rst_b = 0`, `mcu_reset_once = 1` |
| `BOOT_ERROR` | `mcu_rst_b = 0`, `cptra_rst_b = 0`, `cptra_ss_rst_b_o = 1`, `fsm_error = 1` |


| Diagram label or reset signal | Meaning |
| --- | --- |
| `reset_ready*` | `min_mcu_rst_count_elapsed && mcu_sram_fw_exec_region_lock` |
| `from_mcu_reset*` | `boot_fsm_prev == BOOT_RST_MCU`; `!from_mcu_reset*` means the comparison is false |
| `Warm / power-good reset*` | Global reset entry: `warm_reset` forces idle on a clock edge, or `mci_pwrgood = 0` asynchronously resets the FSM |
| `Bad FSM register value*` | The state register contains an unused encoding; selects BOOT\_ERROR unless overridden by reset |
| `warm_reset` | Active-high, synchronized and delayed indication of active-low `cptra_ss_rst_b_i` (`mci_rst_b` inside MCI) |

#### CSS-BootFSM Glitch Protection

The CSS-BootFSM uses state encodings with a minimum Hamming distance of 5 to detect state-register corruption. This protection detects invalid state encodings; it does not detect corruption that changes one valid encoding into another.

In normal operation (`scan_mode == 0`), detection of an invalid state encoding causes the following:

1. The FSM enters BOOT\_ERROR and holds MCU and Caliptra in reset, without the MCU halt handshake.
2. Subsystem reset (`cptra_ss_rst_b_o`) is deasserted so the SOC can access MCI registers.
3. HW\_ERROR\_FATAL.fsm\_error is set and `all_error_fatal` is asserted. This error cannot be masked.
4. HW\_FLOW\_STATUS.boot\_fsm reports 0xF. Normal-state values remain 0x0 through 0xB; the CSR and DMI addresses are unchanged.

**Recovery**

1. Apply warm reset or cycle power-good to return the FSM to BOOT\_IDLE and clear `all_error_fatal`. 
2. After warm reset, clear the retained HW\_ERROR\_FATAL.fsm\_error bit using write-one-to-clear (W1C). Power-good reset clears this bit automatically.

A software clear alone does not exit BOOT\_ERROR or clear the fatal output. The status bit can be set again while the FSM remains in BOOT\_ERROR. 

### Watchdog Timer

The Watchdog Timer within the MCI is a crucial component designed to enhance the reliability and robustness of the SoC. This timer monitors the operation of the system and can trigger a system reset if it detects that the system is not functioning correctly. The Watchdog Timer is configurable through CSRs and provides various timeout periods and control mechanisms to ensure the system operates within defined parameters.
The Watchdog timer contains two different timers. These timers can be configured in two different modes:

1. Cascade
2. Independent

In cascade mode when the first timer reaches a timeout two things will happen:

1. An error interrupt will be triggered
2. Timer 2 will start counting

If the WDT is not serviced before Timer 2 times out two things happen:

1. NMI output pin is asserted
2. NMI HW_ERROR_FATAL is triggered which can assert an error_fatal on the MCI port.

In Independent mode the two timers are completely independent of each other. When they timeout an error interrupt will be asserted. The NMI will never be asserted while in independent mode.

### MCU Mailbox

There are 2 mailboxes in the MCI. Each Mailbox component of the MCI allows for secure and restricted communication between external SoC entities and the MCU. This communication channel is essential for exchanging control messages, status updates, and other critical information that the MCU will use to monitor system boot, firmware updates, and security critical operations. Mailboxes are designed to ensure that only authorized entities can access and communicate through it, preserving the integrity and security of the SoC operations.

#### MCU Mailbox Limited Trusted AXI users

There are 5 trusted AXI Users determined at build time via parameters or via MCI lockable registers. These users, a default user 0xFFFF_FFFF, and MCU are the only AXI users that can access or obtain a lock on the mailbox.

Any untrusted AXI user trying to read or write the mailbox will receive an AXI error response ([MCU Mailbox Errors](#mcu-mailbox-errors)).

Trusted users always have read access to the CSRs in the mailbox, but require MBOX [lock](#mcu-mailbox-locking) to write the CSRs. SRAM reads and writes require the trusted user to be the current [exclusive SRAM owner](#mcu-mailbox-sram-ownership).

#### MCU Mailbox Locking

A Requester will read the "LOCK" register to obtain a lock on the mailbox. This is a read-set register, the lock is acquired when read returns 0. The Requester must be a [Trusted user](#mcu-mailbox-limited-trusted-axi-users). Once the lock is obtained the Requester has read access to the mailbox CSRs and, while the Requester is the current [SRAM owner](#mcu-mailbox-sram-ownership), write access to:

- CMD, DLEN and EXECUTE registers
- mailbox SRAM

Unlocking/releasing occurs when the current SRAM owner writes 0 to the EXECUTE register. The Requester can release only while it owns the SRAM: before it writes `EXECUTE=1`, or after ownership returns to it. Once `EXECUTE=1` hands the SRAM to Root, the Requester cannot abort the transaction. After releasing the mailbox the SRAM is zeroed out([MCU Mailbox SRAM Clearing](#mcu-mailbox-sram-clearing)).

On MCI reset release the MCU MBOX is locked for MCU. The MCU shall set the DLEN to the size of the SRAM and release the MBOX, causing the SRAM to be zeroed. This is done to prevent data leaking between warm resets via the SRAM.

#### MCU Mailbox Target User

A Target user is a
[trusted AXI user](#mcu-mailbox-limited-trusted-axi-users) that Root selects to
participate in a mailbox transaction. Root, typically MCU, is the only agent
that programs `TARGET_USER` and `TARGET_USER_VALID`.

Root shall write the Target AXI identity to `TARGET_USER` and then write
`TARGET_USER_VALID=1`. The numeric value in `TARGET_USER` has no ownership
meaning while valid is 0. 

While `TARGET_USER_VALID=0`, Root may write either target configuration
register. Writing `TARGET_USER_VALID=1` locks both registers against all
software writes. Software cannot retarget the mailbox or clear valid after the
grant. Hardware clears and unlocks both registers on a terminal
`TARGET_STATUS` write or when the mailbox is released.

One example of when a Target user becomes necessary is when the SOC wants
Caliptra to process a MBOX request. The SOC will obtain a lock, MCU will see the
command request is for Caliptra, MCU will program Caliptra as the Target user,
set `TARGET_USER_VALID`, and notify Caliptra.

Another example is when MCU itself obtains the mailbox lock. It will program a
Target user, set `TARGET_USER_VALID`, and notify the Target user via AXI or
some other mechanism.

A Target user has read access to the mailbox CSRs, and write access to:

- TARGET_STATUS register
- DLEN register and mailbox SRAM while it is the current [SRAM owner](#mcu-mailbox-sram-ownership)

The Target user shall finish all SRAM and DMA accesses before writing a
terminal `TARGET_STATUS` value, because that write ends its
[SRAM ownership](#mcu-mailbox-sram-ownership).

If a second Target user is required, MCU shall wait for the first Target to
publish a terminal `TARGET_STATUS` during normal operation. Hardware clears
`TARGET_USER` and `TARGET_USER_VALID` on that write, after which MCU can
program and validate the next Target user. `EXECUTE` remains 1 and the SRAM
contents are preserved, so a re-grant does not require releasing the mailbox.


#### MCU Mailbox SRAM Ownership

The SRAM owner is derived from mailbox state. Ownership is a combinational function of the mailbox
registers, evaluated in the following precedence order.

```mermaid
%%{init: {"flowchart": {"curve": "basis"}}}%%
flowchart TD
    accTitle: MCU mailbox SRAM owner resolution
    accDescr: A decision tree resolving the single exclusive SRAM owner from the lock, release, zeroization, EXECUTE, TARGET_USER_VALID, and CMD_STATUS state.

    Q1{"MBOX_LOCK set?"}
    Q2{"Releasing or SRAM zeroizing?"}
    Q3{"EXECUTE = 1?"}
    Q4{"TARGET_USER_VALID = 1?"}
    Q5{"CMD_STATUS = BUSY?"}

    NONE(["No software owner"])
    TGTO(["TARGET_USER agent"])
    ROOTO(["Root AXI user"])
    HOLD(["Lock holder"])

    Q1 -- No --> NONE
    Q1 -- Yes --> Q2
    Q2 -- Yes --> NONE
    Q2 -- No --> Q3
    Q3 -- No --> HOLD
    Q3 -- Yes --> Q4
    Q4 -- No --> Q5
    Q4 -- Yes --> TGTO
    Q5 -- No --> HOLD
    Q5 -- Yes --> ROOTO
```

Because ownership is combinational, each register write below is what moves
the exclusive owner from one agent to the next.

| Event | New exclusive SRAM owner |
|---|---|
| MCI reset | Root, as the reset lock holder |
| `LOCK` read returns 0 | The reading agent becomes lock holder |
| `EXECUTE=1` while `TARGET_USER_VALID=0` | Root |
| Root writes `TARGET_USER_VALID=1` while `EXECUTE=1` | The agent named by `TARGET_USER` |
| Target writes terminal `TARGET_STATUS` | Root, and hardware clears `TARGET_USER` and `TARGET_USER_VALID` |
| MCU writes non-BUSY `CMD_STATUS` | Lock holder |
| SRAM owner writes `EXECUTE=0` | None, and hardware begins zeroization |
| Zeroization completes | None, `LOCK` clears and the mailbox is reusable |

Writing `EXECUTE=0` revokes all software SRAM access and enters zeroization.

`CMD`, `DLEN` and `EXECUTE` write access follows SRAM ownership. Only the
current SRAM owner may write them, and writes from any other agent are dropped.
The agent that produced the data in the SRAM is the agent that reports its
length. The Requester cannot change or abort a request once `EXECUTE=1` hands
it to Root, while Root or a Target can end the transaction with `EXECUTE=0`
while it owns the SRAM.

**NOTE**: Neither the Requester nor Root can reclaim the mailbox from a Target
that never writes a terminal `TARGET_STATUS` or `EXECUTE=0`. Only an MCI reset
recovers it.

#### MCU Mailbox Status Registers

`CMD_STATUS` and `TARGET_STATUS` use the following encodings:

| Value | Meaning |
|---:|---|
| 0 | BUSY |
| 1 | DATA_READY |
| 2 | COMPLETE |
| 3 | FAILURE |

The two status registers serve different polling domains. Only MCU writes
`CMD_STATUS`, and the original Requester polls it. Only the current Target
writes `TARGET_STATUS`, and MCU reads it. A terminal Target status shall not be
visible as command completion to the original Requester until MCU separately
writes a terminal `CMD_STATUS`.

Hardware resets `TARGET_STATUS` to BUSY on each Target handoff.

`CMD_STATUS` is not used when MCU is the Requester, because there is no
external Requester to serve. In that case MCU reads `TARGET_STATUS` directly.

`MBOX_HW_STATUS.SRAM_OWNER` reports the current exclusive SRAM owner:

| Value | Owner |
|---:|---|
| 0 | None |
| 1 | Requester/lock holder |
| 2 | Root AXI user, typically MCU |
| 3 | Target selected by `TARGET_USER` while `TARGET_USER_VALID=1` |

#### MCU Mailbox Fully addressable SRAM

The SRAM is fully addressable and reads are not destructive in this mailbox.

**Min Size**: 0

**Max Size**: 2MB

If set to 0 the mailbox is not instantiated.

Accesses must be DWORD aligned and BYTE accesses are not supported by the SRAM.

#### MCU Mailbox SRAM Clearing

When the mailbox lock is released the SRAM is zeroed out from 0 to max DLEN set during the locking period. The flow for clearing the SRAM is:

1. Requester releases lock
2. MCU SRAM starts clearing
3. MCU SRAM clearing ends
4. Mailbox is unlocked

The Requester is locked out of the mailbox after step 1, even though the lock isn't cleared until step 4.

It is expected that agents write their content from 0 to DLEN. If an agent writes outside of this SRAM area, there is no security guarantee for that content because that data would not be zeroized between mailbox operations.

**NOTE**: When DLEN = 0 the entire MBOX SRAM is cleared.

#### MCU Mailbox Interrupts

The following interrupts are sent to MCU:

| **Interrupt** | **Signal** | **Description**     |
| :---------         | :---------     | :---------     |
| SOC request MBOX             | `notif_mbox*_soc_req_lock` | Asserted when MCU has MBOX lock and an SOC agent tries to obtain the lock. MCU can decide to release the mailbox if this happens.        |
| Mailbox data available from SOC             | `notif_mbox*_cmd_avail` | Asserted when a SOC agent gets lock and asserts the EXECUTE register, indicating data is available for MCU.        |
| Target complete          | `notif_mbox*_target_done` | Asserted when the Target user writes a terminal TARGET_STATUS.         |

Each interrupt has a corresponding enable, status, trigger, and count register
field in the MCI register block, named with the `_en`, `_sts`, `_trig`, and
`_intr_count_r` suffixes.

The following signal is available for SOC consumption.

| **Interrupt** | **Signal** | **Description**     |
| :---------         | :---------     | :---------     |
| Mailbox data available from MCU             | `cptra_ss_soc_mcu_mbox*_data_avail` | Asserted while MCU holds the mailbox lock and EXECUTE is 1.  |


#### MCU Mailbox Errors

Each mailbox has the following errors:

| **Error Type** | **Response**     | **Description** |
| :---------         | :---------     | :---------     |
| Untrusted User Access | Read:<br>&nbsp;- Data return 0 <br>&nbsp;- AXI Error<br>Write:<br>&nbsp;- Data dropped<br>&nbsp;- AXI Error | When an [Untrusted user](#mcu-mailbox-limited-trusted-axi-users) tries to access any address within the MBOX. |
| Trusted User Illegal Access | Read:<br>&nbsp;- Data return 0 <br>Write:<br>&nbsp;- Data dropped| When a [Trusted user](#mcu-mailbox-limited-trusted-axi-users) tries to:<br>- Access mailbox SRAM when it is not the current owner<br>- Write a register it does not have access to<br>- Access an illegal SRAM address within the mailbox |
| Single Bit ECC Error |- Interrupt to MCU<br>- Mailbox ECC SB status set<br>- Data corrected | Single bit ECC error while reading Mailbox. |
| Double Bit ECC Error |- Error interrupt to MCU<br> - HW_NON_FATAL error set for SOC consumption<br>- Mailbox ECC DB status set<br>- Invalid data returned | Double bit ECC error while reading Mailbox. |

Whenever an agent reads data from the SRAM they either need to consume the Double Bit ECC interrupt wire or check the MCU Mailbox status registers to know if the data they received is valid.

#### MCU Mailbox MCU Access

MCU has read access to the mailbox CSRs at all times. MCU write access is
determined by its role in the current transaction, and follows the
[status register](#mcu-mailbox-status-registers) writer rules.

Root is the only agent that may write `TARGET_USER` and
`TARGET_USER_VALID`. Both registers are writable only while
`TARGET_USER_VALID=0`. See
[MCU Mailbox Target User](#mcu-mailbox-target-user).

When an external Requester holds the lock, MCU is the only agent that may write
`CMD_STATUS`.

`CMD`, `DLEN` and `EXECUTE` follow [SRAM ownership](#mcu-mailbox-sram-ownership).
MCU has write access to them while it is the current SRAM owner, as the lock
holder or as Root, so it can report the length of a response it produced.

| CSR | MCU holds the lock | An external Requester holds the lock |
|---|---|---|
| `CMD` | RW while MCU owns the SRAM | RW while MCU owns the SRAM |
| `DLEN` | RW while MCU owns the SRAM | RW while MCU owns the SRAM |
| `EXECUTE` | RW while MCU owns the SRAM | RW while MCU owns the SRAM |
| `TARGET_USER` | RW while `TARGET_USER_VALID=0` | RW while `TARGET_USER_VALID=0` |
| `TARGET_USER_VALID` | RW while 0 | RW while 0 |
| `CMD_STATUS` | Unused | RW |
| `TARGET_STATUS` | RO | RO |
| `LOCK`, `USER` | Per mailbox locking rules | Per mailbox locking rules |

MCU can access mailbox SRAM only while MCU is the current
[SRAM owner](#mcu-mailbox-sram-ownership).

#### MCU Mailbox Address Map

| Start Address    | End Address      | Name              | Description               |
|------------------|------------------|-------------------|---------------------------|
| 0x0000_0000      | 0x01F_FFFF*      | MBOX SRAM        | Mailbox SRAM              |
| 0x0020_0000      | 0x020_003F       | MBOX CSR        | Mailbox Control Status Registers              |

  *NOTE: MBOX SRAM size is configurable, but MBOX always reserves 2MB address space. See [MCU Mailbox Errors](#mcu-mailbox-errors) for how access to and invalid SRAM address are handled.

[MCU MBOX Register Spec](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top.mcu_mbox0_csr)

### MCU SRAM

![](images/MCI-MCU-SRAM-Diagram.png)

The MCU SRAM provides essential data and instruction memory for the Manufacturer Control Unit. This SRAM bank is utilized by the MCU to load firmware images, store application data structures, and create a runtime stack. The SRAM is accessible via the AXI interface and is mapped into the MCI's memory space for easy access and management. Exposing this SRAM via a restricted API through the SoC AXI interconnect enables seamless and secured Firmware Updates to be managed by Caliptra.

**Min Size**: 4KB

**Max Size**: 2MB

AXI USER filtering is used to restrict access within the MCU SRAM based on system state and accessor. Access permissions are based on the AXI USER input straps (either the MCU SRAM Config AXI_USER, or the MCU IFU/LSU AXI USERS). Any write attempt by an invalid AXI_USER is discarded and returns an error status. Any read attempt returns 0 data and an error status.
The MCU SRAM contains two regions, a Protected Data Region and an Updatable Execution Region, each with a different set of access rules.

After each MCU reset the Updateable Execution Region may only be read/written by MCU SRAM Config User (typically Caliptra) prior to mcu_sram_fw_exec_region_lock input signal is set. Once fw_exec_region_lock is set it can be read/written by the MCU IFU or MCU LSU until MCU reset is asserted.

The Protected Data Region is only ever read/write accessible by MCU LSU.
The span of each region is dynamically defined by the MCU ROM during boot up. Once MCU has switched to running Runtime Firmware, the RAM sizing shall be locked until any SoC-level reset. ROM uses the register FW_SRAM_EXEC_REGION_SIZE to configure the SRAM allocation in 4KB increments. FW_SRAM_EXEC_REGION_SIZE counts in base 0 meaning the smallest the Updateable Execution Region size can be is 4KB. It is possible for the entire SRAM to be allocated to the Updatable Execution Region and there be no Protected Data Region.

The entire MCU SRAM has ECC protection with no ability to disable. Single bit errors are detected and corrected. Double bit errors are detected and error.

**MCI actions for single bit errors:**

- Correct data and pass corrected data back to the initiator.
- Send maskable interrupt notification to MCU.

**MCI actions for double bit errors:**

- AXI SLVERR response to the initiator
- HW_ERROR_FATAL asserted and sent to SOC

MCU SRAM is accessible via DMI, see [DMI MCU SRAM Access](#dmi-mcu-sram-access) for more details.

#### MCU Hitless Update Handshake

The hitless flow is described in full in [Caliptra Top Spec](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#subsystem-support-for-hitless-updates). The [Caliptra SS Integration Spec](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSIntegrationSpecification.md#mci) contains all MCI warm reset and hitless update flows and restrictions. This section is focused on the HW registers both Caliptra and MCU will used to complete the flow.

MCI tracks three different ```RESET_REASON``` in its register bank:

| Reset type    | Description     |
|------------------|------------------|
|```WARM_RESET```| MCI reset cycle. MCU SRAM has FW image but need Caliptra interaction before jumping to the FW image.|
| ```FW_BOOT_UPD_RESET```      | First hitless update since MCI warm reset. MCU SRAM needs full initialization.      |
| ```FW_HITLESS_UPD_RESET```      | Second or greater hitless update since MCI warm reset. MCU SRAM can be partially initialized since valid content still exists in the MCU SRAM from previous firmware.|

```WARM_RESET``` will be set by hardware when a warm reset occurs. It should be cleared by the Caliptra Core during a firmware boot or hitless update flow.

```FW_BOOT_UPD_RESET``` and ```FW_HITLESS_UPD_RESET``` are typically set and cleared by the Caliptra Core during a firmware boot or hitless update flow. If Caliptra Core is not used in the design, the SoC needs to designate a different trusted entity to control these registers.

```FW_EXEC_CTLR[2]``` is an input signal to the MCI and is sent as an interrupt (```notif_cptra_mcu_reset_req_sts```) to the MCU. This interrupt should be cleared by the MCU before it requests a reset with ```RESET_REQUEST.req```. After a warm reset, setting ```FW_EXEC_CTRL[2]``` will trigger an interrupt to the MCU, indicating that the MCU should reset itself with ```RESET_REQUEST.req```. After the first MCU reset request, when this input signal is cleared, it triggers the interrupt. The MCU is held in reset until ```FW_EXEC_CTRL[2]``` is set, with a minimum reset time determined by the ```MIN_MCU_RST_COUNTER``` MCI parameter.

### MCU ROM Patch SRAM

MCI hosts a dedicated MCU ROM patch SRAM so integrators can fix MCU ROM bugs on pre-production parts. MCU ROM loads the patch (for example from the vendor non-secret fuse partition) and fetches patch instructions from it.

A patched device must never run in production or provision device identity, so hardware enforces:

- **Write window:** MCU LSU only, and only while the LC state is TEST_LOCKED0-6, TEST_UNLOCKED0-7 or DEV, and Caliptra core has not yet left reset in the current power cycle (checked both at the MCI boot sequencer and at the Caliptra core reset input). The window closes when Caliptra core is first released and stays closed until the next cold reset.
- **Patch flag:** the first accepted write sets a flag that is only cleared by cold reset. The flag is stable before Caliptra core boots and is readable in `HW_FLOW_STATUS.mcu_rom_patch_active`.
- **Sequential load:** patch words must be written in order from offset 0. A hardware write pointer counts them and is only cleared by cold reset.
- **Fetch:** MCU IFU/LSU reads (MCU ROM and MCU RT FW) are allowed only below the write pointer and while the LC condition still holds. The patch survives warm resets, so MCU ROM does not reload it and MCU RT FW can call patched ROM functions. Only words MCU ROM wrote in the current power cycle can execute, so stale or preloaded SRAM content can never be fetched, and a stale patch cannot run after an LC transition to PROD.
- **Identity:** while the flag is set, the UDS and Field Entropy delivered to Caliptra core are zeroized, and the fuse controller filter discards DAI write and digest commands to the UDS and Field Entropy fuses.
- **Release:** if no patch was loaded, the SRAM is released as data memory to any AXI user once MCU RT FW is running (MCU released from reset with the FW exec region locked). It is never fetchable while released, and a warm reset closes it again until MCU RT FW is running. A loaded patch is never released, because MCU ROM needs it again after a warm reset.

The patch SRAM is optional: setting `MCU_ROM_PATCH_SRAM_SIZE_KB` to 0 removes it, leaving its address window unmapped.

See the Integration Specification for the address map and interface details.

### MCI AXI Subordinate

MCI AXI Subordinate decodes the incoming AXI transaction and passes it onto the appropriate submodule within MCI.

The MCI AXI Sub will respond with an AXI error if one of the following conditions is met:

1. Submodule error response

AXI access misses are:

1. Writes dropped
2. Reads return 0

### MCI Interrupts

![](images/MCI-Interrupts.png)

All interrupt status and control registers live in the CSR block. Each interrupt has the following properties:

- Status: W1C for SW to clear
- Enable: Prevents status from propagating. It does not block the status from being set.
- SW Trigger: Ability for SW to manually trigger the interrupt. Typically used for debug.
- Counter: Counts number of times the interrupt event was detected (SW or HW).

There are two different groups of interrupts

- Error
- Notification

Each group of interrupts has its own global status and enable registers that are an aggregate of all interrupts in the group. These status and enable registers have the same properties as the individual interrupt status and enable registers.

All interrupt groups are ORed and sent out on a signal mci_intr pin.

SW access to all interrupt registers are restricted to MCU.

MCI aggregates other Caliptra SS interrupts in this infrastructure. To clear these interrupts FW must:

1. Service the interrupt at the IP source.
2. Clear the interrupt in MCI.

Interrupts that are aggregated in MCI:

1. Caliptra MBOX data available
2. [OTP FC Done Interrupt](https://github.com/lowRISC/opentitan/blob/backport-25674-to-earlgrey_1.0.0/hw/ip/otp_ctrl/doc/interfaces.md#interrupts)

### MCI Error handling

MCI aggregates the error information (Fatal, Non-Fatal errors from Caliptra, any error signals that fuse controller, i3c etc.) and provides subsystem level FATAL and NON FATAL error signals. For all the error information being collected from other subystem modules, MCI also provides masking capability for MCU FW to program/enable based on SOC specific architectures to provide maximum flexibility.

![](images/MCI-error-agg.png)

MCI internal hardware fatal errors are reported in HW\_ERROR\_FATAL and can be masked through internal\_hw\_error\_fatal\_mask, except for fsm\_error (bit 3). Its mask field, mask\_fsm\_error, is read-only 0. This boot-FSM error does not generate an MCU interrupt; the SOC handles it while MCU and Caliptra are held in reset.

Clearing a fatal status bit does not deassert `all_error_fatal`; reset is required. For fsm\_error, follow the reset-then-W1C steps in [CSS-BootFSM Glitch Protection](#css-bootfsm-glitch-protection).

Aggregate error register assignments are documented in the
[MCI register specification](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top.mci_reg).

Regions of 6 bits in the aggregate error registers are reserved for each component.
MCU and Caliptra errors are connected to appropriate severity levels.
Lifecycle controller, fuse controller and I3C are connected to both severities.
Masks are used to set the severity of each error for these components. These can be configured by integrators, ROM, or runtime firmware.

| **Error Register Bits** | **Component**         | **Default Error Severity** | **Description**          |
| :---------              | :---------            | :---------                 |:---------                |
| Aggregate error[5:0]    | Caliptra core         | Both                       | [Caliptra errors](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#error-reporting-and-handling) |
| Aggregate error[11:6]   | MCU                   | Both                       | DCCM double bit ECC error is fatal <br> DCCM single bit ECC error is non-fatal |
| Aggregate error[17:12]  | Life cycle controller | Fatal                      | [LCC alerts [14:12]](https://opentitan.org/book/hw/ip/lc_ctrl/doc/interfaces.html#security-alerts) |
| Aggregate error[23:18]  | OTP Fuse controller   | Fatal                      | [FC Error [23]](https://opentitan.org/book/hw/top_earlgrey/ip_autogen/otp_ctrl/doc/interfaces.html#interrupts), [FC alerts [22:18]](https://opentitan.org/book/hw/top_earlgrey/ip_autogen/otp_ctrl/doc/interfaces.html#security-alerts) |
| Aggregate error[29:24]  | I3C                   | Non-Fatal                  | [Peripheral reset [25]](https://github.com/chipsalliance/i3c-core/blob/main/doc/source/overview.md#other-features) and [escalated reset [24]](https://github.com/chipsalliance/i3c-core/blob/main/doc/source/overview.md#other-features) pins from I3C   |
| Aggregate error[31:30]  | Spare bits            | None                       | Spare bits for integrator use |

MCI also generates error signals for its own internal blocks, specifically for MCU SRAM & mailboxes double bit ECC and WDT.

![](images/MCI-internal-error.png)

**Masking exception:** HW\_ERROR\_FATAL.fsm\_error bypasses the programmable hardware-fatal masking shown in this diagram and cannot be masked.

### MCI Fuse Storage Support

MCI also provides capability to store fuses required for Caliptra subsystem for Caliptra core's usage for production debug unlock feature. MCU will read the fuse controller for the production debug unlock hashes, write to the corresponding `PROD_DEBUG_UNLOCK_PK_HASH_REG` registers in the MCI block and lock the registers from being changed by MCU RT FW. The lock is set by writing `1` to bit 0 (`done`) of `SS_CONFIG_DONE_STICKY`.

### MCU Timer

Standard RISC-V timer interrupts for MCU are implemented using the mtime and mtimecmp registers defined in the RISC-V Privileged Architecture Specification. Both mtime and mtimecmp are included in the MCI register bank, and are accessible by the MCU to facilitate precise timing tasks. Frequency for the timers is configured by the SoC using the dedicated timer configuration register, which satisfies the requirement prescribed in the RISC-V specification for such a mechanism. These timer registers drive the timer_int pin into the MCU.

### MCU Trace Buffer

![](images/MCI-MCU-Trace-Buffer-Diagram.png)

MCI hosts the MCU trace buffer. It can hold up to 64 trace packets, see [MCU Trace Buffer Packet](#mcu-trace-buffer-packet) for the data format. Read access to the trace buffer is controlled by the LCC state Translator. When Debug Locked all AXI and DMI accesses to the trace buffer are rejected. See [MCU Trace Buffer Error Handling](#mcu-trace-buffer-error-handling) for expected response while Debug Locked.

Note: trace is **collected continuously** whenever the selected trace source is valid, independent of the security state; the debug-unlock gate applies only to *read access* (AXI/DMI), not to collection.

##### Trace Source Select (MCU vs Caliptra core)

The trace buffer can capture the instruction-retire trace of either the MCU (VeeR) core or the Caliptra core. The source is selected by the `CTRL.cptra_core_sel` field in the trace buffer CSR (0 = MCU core trace, the default; 1 = Caliptra core trace).

Note: When Caliptra core tracing is selected (`CTRL.cptra_core_sel = 1`), a Caliptra core hitless firmware update may result in one corrupted trace-buffer entry at the core reset boundary.

MCU RISC-V processor can enable/disable its own tracing with an internal CSR, by default it is enabled. Within MCI there is no way to disable traces; only the read-access debug gating and the source select above apply.

The trace buffer is a circular buffer where the oldest data is overwritten by new traces when the buffer is full. When a trace packet is stored the write pointer increments by [MCU Trace Buffer Packet Size](#mcu-trace-buffer-packet)/DWORD

The trace buffer is reset when MCI reset is asserted (warm reset).

![](images/MCI-MCU-Trace-Buffer-Circular-Diagram.png)

#### MCU Trace Buffer SW Interface

Below is the SW interface to extract trace data:

| **Register Name** | **Access Type**     | **Description**     |
| :---------         | :---------     | :---------|
| DATA               | RO        | Trace data at READ_PTR location|
| READ_PTR           | RW        | Read pointer in trace buffer for DATA. NOTE: this is not an address, meaning increment by 1 to get the next entry. |
| WRITE_PTR          | RO        | Offset to store next trace entry in trace buffer. If VALID_DATA is set, WRITE_PTR - 1 is the newest trace entry.              |
| STATUS.VALID_DATA         | RO        | Indicates at least one entry is valid in the trace buffer.      |
| STATUS.WRAPPED            | RO        | Indicates the trace buffer has wrapped at least once. Meaning all entries in the trace buffer are valid. If 0, then the oldest entry in the buffer is at ptr=0. If 1, the oldest entry is at WRITE_PTR|
| CONFIG.TRACE_BUFFER_DEPTH | RO        | Indicates the total number of 32 bit entries in the trace buffer. TRACE_BUFFER_DEPTH - 1 is the last valid WRITE/READ_PTR entry in the trace buffer. NOTE: This is the trace buffer depth and not the number of [MCU Trace Buffer Packets](#mcu-trace-buffer-packet). |

[MCU Trace Buffer Registers Spec](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top.mcu_trace_buffer_csr)

#### MCU Trace Buffer Packet

A single MCU trace packet is more than 32 bits, meaning each trace takes up more than one READ/WRITE_PTR entry. Trace data is stored in the following format:

![](images/MCI-MCU-Trace-Buffer-Data.png)

Assuming there is only one trace stored in the trace buffer the WRITE_PTR would read as 0x4. To get the entire trace packet the user would need to read offsets 0x0, 0x1, 0x2, and 0x3.

#### MCU Trace Buffer Extraction

To extract trace buffer data the user should send the following transaction:

1. Write READ_PTR
2. Read DATA

Repeat these steps until all data required has been extracted.

The user should use the combination of WRITE_PTR, VALID_DATA, WRAPPED, and TRACE_BUFFER_DEPTH to know where valid data lives in the trace buffer.

#### MCU Trace Buffer Error Handling

AXI access to the MCU Trace Buffer while not in debug mode will result in an AXI error.

DMI access to the MCU Trace Buffer while not in debug mode will result in writes being dropped and reads returning 0.

If the user sets the READ_PTR > (TRACE_BUFFER_DEPTH - 1) and tries to read the DATA register, the behavior is undefined.

## MCI Debug

### MCI Debug Access

MCI provides DMI access via MCU TAP and a DEBUG AXI USER address for debug access to MCI.

#### MCI DMI

**NOTE: DMI access to MBOX0/1 is not supported in Caliptra Subsystem 2.2.0. Addresses 0x50-0x57 are reserved; access the MCU mailboxes over AXI instead.**
![](images/MCI-DMI-Interface.png)

The DMI port on MCU is a dedicated interface that is controlled via the MCU TAP interface. MCI provides two services when it comes to DMI:

1. MCU DMI enable control (uncore and core)

2. DMI interface for debug access to MCI address space

##### MCU DMI Enable Control

The MCU has two different DMI enables:

1. Core
   - Access to internal MCU registers
2. Uncore
   - Access to MCI registers

MCI provides the logic for these enables. When the following condition(s) are met the enables are set:

**MCU Core Enable**: Debug Mode

**MCU Uncore Enable**: Debug Mode **OR** LCC Manufacturing Mode **OR** debug intent asserted (effective debug intent — physical strap **OR** `SS_DEBUG_INTENT_MCU`)

*Note: These are the exact same controls Calipitra Core uses for DMI enable*

##### MCI DMI Interface

The MCI DMI Interface gives select access to the blocks inside MCI.

Access to MCI's DMI space (MCU Uncore) is split into two different levels of security:

| **Access** 	| **Description** 	|
| :--------- 	| :--------- 	|
| **Debug Locked**|  Registers and memories behind this security level are always accessible over DMI whenever [MCU uncore DMI enabled](#mcu-dmi-enable-control).|
| **Debug Unlock**|  Registers and memories behind this security level are only accessible over DMI when LCC is Debug Unlocked.|

Illegal accesses will result in writes being dropped and reads returning 0.

*NOTE: MCI DMI address space is different than MCI AXI address space.*

##### MCI DMI Memory Map

| Register Name | DMI Address | Access Type | Debug Locked Access | Debug Unlock Access |
| :---- | :---- | :---- | :---- | :---- |
| **NOT SUPPORTED IN 2.2.0** MBOX0\_DLEN | 0x50 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX0\_DOUT | 0x51 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX0\_STATUS | 0x52 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX0\_DIN | 0x53 | WO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX1\_DLEN | 0x54 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX1\_DOUT | 0x55 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX1\_STATUS | 0x56 | RO | Yes |  |
| **NOT SUPPORTED IN 2.2.0** MBOX1\_DIN | 0x57 | WO | Yes |  |
| MCU\_SRAM\_ADDR | 0x58 | RW |  | Yes |
| MCU\_SRAM\_DATA | 0x59 | RW |  | Yes |
| MCU\_TRACE\_STATUS | 0x5A | RO |  | Yes |
| MCU\_TRACE\_CONFIG | 0x5B | RO |  | Yes |
| MCU\_TRACE\_WR\_PTR | 0x5C | RO |  | Yes |
| MCU\_TRACE\_RD\_PTR | 0x5D | RW |  | Yes |
| MCU\_TRACE\_DATA | 0x5E | RO |  | Yes |
| HW\_FLOW\_STATUS | 0x5F | RO | Yes |  |
| RESET\_REASON | 0x60 | RO | Yes |  |
| RESET\_STATUS | 0x61 | RO | Yes |  |
| FW\_FLOW\_STATUS | 0x62 | RO | Yes |  |
| HW\_ERROR\_FATAL | 0x63 | RO | Yes |  |
| AGG\_ERROR\_FATAL | 0x64 | RO | Yes |  |
| HW\_ERROR\_NON\_FATAL | 0x65 | RO | Yes |  |
| AGG\_ERROR\_NON\_FATAL | 0x66 | RO | Yes |  |
| FW\_ERROR\_FATAL | 0x67 | RO | Yes |  |
| FW\_ERROR\_NON\_FATAL | 0x68 | RO | Yes |  |
| HW\_ERROR\_ENC | 0x69 | RO | Yes |  |
| FW\_ERROR\_ENC | 0x6A | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_0 | 0x6B | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_1 | 0x6C | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_2 | 0x6D | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_3 | 0x6E | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_4 | 0x6F | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_5 | 0x70 | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_6 | 0x71 | RO | Yes |  |
| FW\_EXTENDED\_ERROR\_INFO\_7 | 0x72 | RO | Yes |  |
| RESET\_REQUEST | 0x73 | RW |  | Yes |
| MCI\_BOOTFSM\_GO | 0x74 | RW | Yes |  |
| CPTRA\_BOOT\_GO | 0x75 | RW |  | Yes |
| FW\_SRAM\_EXEC\_REGION\_SIZE | 0x76 | RW |  | Yes |
| MCU\_RESET\_VECTOR | 0x77 | RW |  | Yes |
| SS\_DEBUG\_INTENT | 0x78 | RO |  | Yes |
| SS\_CONFIG\_DONE | 0x79 | RW |  | Yes |
| SS\_CONFIG\_DONE\_STICKY | 0x7A | RW |  | Yes |
| MCU\_NMI\_VECTOR | 0x7B | RW |  | Yes |
| MCI\_DMI\_MCI\_HW\_OVERRIDE ([DMI ONLY Reg](#dmi-only-registers)) | 0x7C | RW |  | Yes |

###### DMI Only Registers

MCI\_DMI\_MCU\_HW\_OVERRIDE

| Field Name | Bits  | Access Type | Description |
| :----      | :---- | :----       | :----       |
| `mcu_sram_fw_exec_region_lock`      | [0]  | RW          | mcu_sram_fw_exec_region_lock control. ORed with input signal giving debugger control if Caliptra Core in reset while attempting MCU reset flow.         |
| `reserved`      | [31:1]  | RW          | Reserved         |

##### DMI MCU SRAM Access

MCU SRAM is only accessable via DMI while in **Debug Unlock**. While in **Debug Unlock** DMI has RW permission to the entire MCU SRAM.

Due to limited DMI address space the MCU SRAM is accessable via a two register mailbox.

- `MCU_SRAM_ADDR`
- `MCU_SRAM_DATA`

The first MCU SRAM address is at address 0x0. The address is byte addressable, but all accesses must be DWORD aligned. Failure to align the address will result in undefined behavior. Access to addresses beyond the MCU SRAM size will result in address wrapping.

To write content to the MCU SRAM the flow is:

1. Write `MCU_SRAM_ADDR`
2. Write `MCU_SRAM_DATA`

To read content from the MCU SRAM the flow is:

1. Write `MCU_SRAM_ADDR`
2. Read `MCU_SRAM_DATA`

There is no error response on the DMI port, so any ECC error must be checked via the ECC registers in the MCI Register Bank.

**Important**: MCU core must be halted to access MCU SRAM via DMI. Failure to do so will result in collisions between the two interfaces and an error will be reported.

##### DMI MCU Trace Buffer Access

Access to the MCU Trace buffer via DMI uses the [MCU Trace Buffer](#mcu-trace-buffer) interface, except `MCU_TRACE_STATUS` (0x5A): bit 0 is `valid_data` and bit 1 is `wrapped`, reversed from AXI `STATUS`.

Access is limited to **Debug Unlock** mode only. Access to this space while not in **Debug Unlock** will result in writes being dropped and reads return 0x0.

### MCI Boot FSM Breakpoint

The MCI Breakpoint is used as a stopping point for debugging Caliptra SS. At this breakpoint the user can either use one of the [MCI Debug Access](#mci-debug-access) mechanisms to configure MCI before bringing MCU or Caliptra out of reset.

#### MCI Boot FSM Breakpoint Flow

1. Assert mci_boot_seq_brkpoint
2. Deassert MCI Reset
3. DEBUG ACCESS TO MCI
4. Set MCI's BRKPOINT_GO register to 1
    - Through one of the [MCI Debug Access](#mci-debug-access) methods.
5. FSM will continue

## MCI Design for Test (DFT)

### Reset Controls

MCI controls various resets for other IPs like MCU and Caliptra Core. When the `scan_mode` input port is set these resets are directly controlled by the mcu_rst_b input intead of the internal MCI logic.

# Caliptra SS USB2

- Caliptra Subsystem 2.2 provides USB2 support
- USB2 supports two USB devices - one for Caliptra MCU usage and one for SOC usage. Both the USB devices are independent of each other. Each device has a separate AXI interfaces with a dedicated DMA SRAM.
- Caliptra SS MCU uses USB Device 0 for streaming boot and MCU supported MCTP scenarios (eg. SPDM, PLDM)
- **Note:** USB Device 1 is dedicated to SOC usage model. SOC usage has all 30 EPs for its usage.
- Please refer to USB2 specification in the [USB2 repo](https://github.com/chipsalliance/USB2) for more details such as
    - USB2 architecture and microarchitecture
    - Virtual hub programming (Caliptra MCU responsibility)
    - USB device programming
    - OCP streaming boot microarchitecture implemented in USB device 0
    - Multi-Device support microarchitecture

## Combo AXI memory map

The Combo AXI interface (`cptra_ss_usb_combo_s_axi_if`) routes accesses to DEV0 control/status registers, the OCP Recovery interface, and the Hub. The [Combo address-map RDL](https://github.com/chipsalliance/usb2/blob/main/systemrdl/usb_combo.rdl) defines their peripheral-relative offsets; the [generated Combo register map](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.usb_combo) shows the layout at example subsystem addresses.

The following map uses the default `USB_C_HUB_FIFO_SIZE = 196` words. Offsets are byte offsets from the SoC-assigned Combo base address.

| Internal block | Start offset | End offset |
|:---------------|:-------------|:-----------|
| DEV0 CSRs | `0x0000` | `0x003F` |
| Unmapped (fixed) | `0x0040` | `0x07FF` |
| OCP Recovery interface | `0x0800` | `0x0FFF` |
| Hub control and descriptor store (parameter-dependent end) | `0x1000` | `0x13FF` |
| Unmapped after Hub (parameter-dependent) | `0x1400` | `0x1FFF` |

The `recovery` instance identifies the recovery block base within the Combo window. Individual recovery register offsets, including `PROT_CAP_0`, are defined by the [USB recovery register RDL](https://github.com/chipsalliance/usb2/blob/main/systemrdl/usb_ocp_recovery_reg.rdl) and [generated recovery register map](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.usb_combo.recovery). SoC address allocation and strap connections are described in [Recovery Interface Base Address Straps](CaliptraSSIntegrationSpecification.md#recovery-interface-base-address-straps).

**`USB_C_HUB_FIFO_SIZE` changes the Hub end offset and the trailing unmapped range; the earlier ranges stay fixed.** The calculation below is derived from the target placement in the [Combo address-map RDL](https://github.com/chipsalliance/usb2/blob/main/systemrdl/usb_combo.rdl) and the DWORD storage layout and rounded aperture described in the [Hub RDL](https://github.com/chipsalliance/usb2/blob/main/systemrdl/usb_hub.rdl). Round the Hub storage size up to its power-of-two aperture, add the Hub base offset, and round the resulting extent up to obtain the Combo window size. Calculate the boundaries as follows (`ceil` rounds up):

```text
N = USB_C_HUB_FIFO_SIZE      (196 to 4096 DWORDs inclusive; default 196)
H = 4 * 2^ceil(log2(N))      (Hub aperture in bytes)
U = 0x1000 + H               (first byte offset after Hub)
C = 2^ceil(log2(U))          (Combo window size in bytes)
```

The Hub ends at `U - 1`. The trailing unmapped range is `U` through `C - 1`; if `U == C`, no trailing unmapped region exists.

Use the matching `HUB_FIFO_WORDS` configuration in the RDL when determining the implemented layout. Size the Combo window and align its SoC base to `C`.

## Ownership and access

| Policy group | Protected resources | Ownership / usage |
|:-------------|:--------------------|:------------------|
| Combo | Combo AXI interface: DEV0 CSRs, Hub control/descriptor storage, and Recovery registers; DEV0 memory AXI interface | MCU owns DEV0 and Hub, sets initial Recovery register values, handles `DEVICE_RESET`, and reports fatal errors in `DEVICE_STATUS`; after Caliptra is online, Caliptra DMA updates the Recovery registers for initial discovery and manages the Streaming Boot flow through INDIRECT FIFO operations. |
| DEV1 | DEV1 CSR and DEV1 memory AXI interfaces | A designated SoC firmware agent owns DEV1; MCU access is optional |

All identities in an allowlist receive the same filter-level read/write authorization across that group. The [integration requirements](CaliptraSSIntegrationSpecification.md#axi-user-filtering) specify which identities the SoC must authorize.

## AXI USER filtering

The Combo and DEV1 policies have independent allowlists and active-high filtering enables. With filtering enabled, a read's `ARUSER` or a write's `AWUSER` must exactly match an entry in the corresponding allowlist. Disabling a filter permits all identities through that filter; see [USB and I3C AXI Access Control](CaliptraSSIntegrationSpecification.md#usb-and-i3c-axi-access-control).

The decision is captured when the read or write address is accepted and retained for the entire request. Later policy changes do not revoke already accepted requests. A denied request never accesses the target: a denied read returns zero data and `SLVERR` on every requested beat; a denied write discards all requested data beats and returns one `SLVERR` response.

Every allowlist entry participates; there are no per-entry enable bits. 

Enables and allowlists are live inputs, not internally sampled straps. The USB block supplies no policy configuration registers, lock, implicit policy defaults, or automatic MCU/Caliptra authorization. SoC provisioning, locking, and reset obligations are defined in [USB and I3C AXI Access Control](CaliptraSSIntegrationSpecification.md#usb-and-i3c-axi-access-control).

## DWORD-only accesses

All four USB AXI interfaces support only aligned 32-bit DWORD accesses. USB AXI checks that the address is 4-byte aligned and that `AxSIZE` is `3'h2`. If not, it rejects the whole burst and returns an error; the target is never accessed.

A rejected read still returns every requested beat, each with zero data and `SLVERR`. A rejected write still accepts every data beat, discards them, and returns a single `SLVERR`. The check does not look at `WSTRB`. USB ignores byte masking, so clearing strobes does not prevent a write to certain bytes.

These are AXI-bus restrictions, not USB packet-length restrictions. The [AXI Access Restrictions](CaliptraSSIntegrationSpecification.md#axi-access-restrictions) specify the required transfer format and software restrictions.
