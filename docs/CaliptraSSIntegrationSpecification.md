<div align="center">
  <img src="./images/OCP_logo.png" alt="OCP Logo">
</div>

<h1 align="center"> Caliptra Subsystem Integration Specification </h1>
<h3 align="center"> Version 2.2.0 </h3>

- [Scope](#scope)
  - [Document Version](#document-version)
  - [Related repositories \& specifications](#related-repositories--specifications)
- [Overview](#overview)
- [Caliptra Subsystem High level diagram](#caliptra-subsystem-high-level-diagram)
- [Integration Considerations](#integration-considerations)
  - [Design Considerations](#design-considerations)
  - [Verification Considerations](#verification-considerations)
- [Verification View of Caliptra Subsystem](#verification-view-of-caliptra-subsystem)
  - [Memory Requirements](#memory-requirements)
- [Caliptra Subsystem Top](#caliptra-subsystem-top)
  - [Parameters \& Defines](#parameters--defines)
  - [Interfaces \& Signals](#interfaces--signals)
    - [Strap Timing Requirements](#strap-timing-requirements)
    - [AXI Interface (axi\_if)](#axi-interface-axi_if)
    - [Caliptra Subsystem Top Interface \& Signals](#caliptra-subsystem-top-interface--signals)
  - [Integration Requirements](#integration-requirements)
    - [Clock](#clock)
    - [Reset](#reset)
    - [Power Good Signal](#power-good-signal)
    - [Connecting AXI Interconnect](#connecting-axi-interconnect)
      - [Recovery Interface Base Address Straps](#recovery-interface-base-address-straps)
      - [USB and I3C AXI Access Control](#usb-and-i3c-axi-access-control)
    - [Caliptra Subsystem Reference Register Map](#caliptra-subsystem-reference-register-map)
    - [FW Execution Control Connections](#fw-execution-control-connections)
    - [Caliptra Core Reset Control](#caliptra-core-reset-control)
    - [Boot FSM Error Reset Behavior](#boot-fsm-error-reset-behavior)
    - [MCU Reset Control](#mcu-reset-control)
  - [SRAM implementation](#sram-implementation)
    - [Overview](#overview-1)
    - [RISC-V internal memory export](#risc-v-internal-memory-export)
    - [SRAM timing behavior](#sram-timing-behavior)
    - [SRAM parameterization](#sram-parameterization)
    - [Example SRAM machine check reliability integration](#example-sram-machine-check-reliability-integration)
      - [Error detection and logging](#error-detection-and-logging)
      - [Error injection](#error-injection)
      - [Caliptra Subsystem error handling flow](#caliptra-subsystem-error-handling-flow)
  - [Programming interface](#programming-interface)
  - [Sequences](#sequences)
  - [How to test](#how-to-test)
- [Caliptra Core](#caliptra-core)
- [MCU (Manufacturer Control Unit)](#mcu-manufacturer-control-unit)
  - [Overview](#overview-2)
    - [Parameters \& Defines](#parameters--defines-1)
  - [MCU Integration Requirements](#mcu-integration-requirements)
    - [Caliptra Core DCLS Corruption-Detection Control](#caliptra-core-dcls-corruption-detection-control)
  - [MCU Core Configuration Customization](#mcu-core-configuration-customization)
  - [MCU DCCM SRAM Sizing](#mcu-dccm-sram-sizing)
  - [MCU SRAM MRAC Considerations](#mcu-sram-mrac-considerations)
    - [Split Memory Mapping](#split-memory-mapping)
    - [Side Effect Considerations](#side-effect-considerations)
    - [iCache Considerations](#icache-considerations)
  - [MCU Programming interface](#mcu-programming-interface)
    - [MCU Linker Script Integration](#mcu-linker-script-integration)
    - [MCU External Interrupt Connections](#mcu-external-interrupt-connections)
- [Fuse Controller](#fuse-controller)
  - [Overview](#overview-3)
  - [Parameters \& Defines](#parameters--defines-2)
  - [Interface](#interface)
  - [Fuse Macro Memory Map and Fuse Controller CSR Address Map](#fuse-macro-memory-map-and-fuse-controller-csr-address-map)
    - [**SOC\_SPECIFIC\_IDEVID\_CERTIFICATE Usage**](#soc_specific_idevid_certificate-usage)
  - [FC Integration Requirements](#fc-integration-requirements)
  - [Direct Access Interface](#direct-access-interface)
  - [Initialization](#initialization)
  - [Programming interface](#programming-interface-1)
  - [Readout Sequence](#readout-sequence)
  - [Sequences: Reset, Boot](#sequences-reset-boot)
  - [UDS \& Field Entropy FIPS Zeroization Sequence](#uds--field-entropy-fips-zeroization-sequence)
  - [FIPS Zeroization Sequence For ECC](#fips-zeroization-sequence-for-ecc)
  - [Miscellaneous Fuse Integration Guidelines](#miscellaneous-fuse-integration-guidelines)
  - [How to test : Smoke \& more](#how-to-test--smoke--more)
  - [Generating the Fuse Partitions](#generating-the-fuse-partitions)
- [Fuse Controller Macro](#fuse-controller-macro)
  - [Overview](#overview-4)
  - [Parameters \& Defines](#parameters--defines-3)
  - [FC Macro Integration Requirements](#fc-macro-integration-requirements)
    - [Generic Strap Port Usage for FC Register Locations](#generic-strap-port-usage-for-fc-register-locations)
      - [Why These Straps Are Needed](#why-these-straps-are-needed)
      - [Strap Definitions](#strap-definitions)
  - [FC Macro Test Interface](#fc-macro-test-interface)
    - [`cptra_ss_otp_dft_en_o` — fuse macro wrapper DFT enable](#cptra_ss_otp_dft_en_o--fuse-macro-wrapper-dft-enable)
  - [Life Cycle OTP Programming Behavior and Integrator Responsibilities](#life-cycle-otp-programming-behavior-and-integrator-responsibilities)
- [Life Cycle Controller](#life-cycle-controller)
  - [Overview](#overview-5)
  - [Parameters \& Defines](#parameters--defines-4)
  - [Interface](#interface-1)
  - [Fuse Macro Memory Map / Fuse Controller CSR Address Map](#fuse-macro-memory-map--fuse-controller-csr-address-map)
  - [LC Integration Requirements](#lc-integration-requirements)
  - [Programming Interface](#programming-interface-2)
  - [Sequences: Reset, Boot](#sequences-reset-boot-1)
  - [How to Test: Smoke \& More](#how-to-test-smoke--more)
    - [Smoke Test](#smoke-test)
    - [Functional Tests](#functional-tests)
    - [Advanced Tests](#advanced-tests)
- [MCI](#mci)
  - [Overview](#overview-6)
  - [Parameters \& Defines](#parameters--defines-5)
  - [Interface](#interface-2)
  - [Memory Map	/ Address map](#memory-map-address-map)
    - [Top Level Memory Map](#top-level-memory-map)
    - [MCU SRAM Memory Map](#mcu-sram-memory-map)
  - [MCI Integration Requirements](#mci-integration-requirements)
    - [Error Aggregation Connectivity Requirements](#error-aggregation-connectivity-requirements)
    - [Subsystem Internal Fuse Controller Initialization Connectivity Requirements](#subsystem-internal-fuse-controller-initialization-connectivity-requirements)
    - [Subsystem Internal Life Cycle Controller Initialization Connectivity Requirements](#subsystem-internal-life-cycle-controller-initialization-connectivity-requirements)
    - [MCI MCU Connectivity Requirements](#mci-mcu-connectivity-requirements)
    - [MCI Caliptra Core Connectivity Requirements](#mci-caliptra-core-connectivity-requirements)
    - [LCC Gasket Connectivity Requirements](#lcc-gasket-connectivity-requirements)
    - [MCU SRAM Sizing Requirements](#mcu-sram-sizing-requirements)
    - [MCU MBOX SRAM Sizing Requirements](#mcu-mbox-sram-sizing-requirements)
  - [Programming interface](#programming-interface-3)
    - [MCI Register Spec](#mci-register-spec)
    - [MCU Mailbox](#mcu-mailbox)
      - [MCU Mailbox Limited Trusted AXI users](#mcu-mailbox-limited-trusted-axi-users)
      - [Reset](#reset-1)
      - [MCU Mailbox Doorbell Command DLEN](#mcu-mailbox-doorbell-command-dlen)
      - [MCU to SOC Target Flow](#mcu-to-soc-target-flow)
      - [SOC Requester to MCU Flow](#soc-requester-to-mcu-flow)
      - [SOC Requester to SOC Target Communication Flow (MCU as intermediary)](#soc-requester-to-soc-target-communication-flow-mcu-as-intermediary)
    - [MCU JTAG/DMI Access](#mcu-jtagdmi-access)
      - [MCU SRAM JTAG Access](#mcu-sram-jtag-access)
    - [MCU Trace Buffer](#mcu-trace-buffer)
    - [MCU Halt Ack Interface](#mcu-halt-ack-interface)
  - [Sequences : Reset, Boot,](#sequences--reset-boot)
    - [MCI Debug Lock Status](#mci-debug-lock-status)
    - [MCI Boot Sequencer](#mci-boot-sequencer)
      - [Breakpoint Flow](#breakpoint-flow)
      - [MCU No ROM Config](#mcu-no-rom-config)
      - [No Caliptra Core Config](#no-caliptra-core-config)
    - [Reset Ordering](#reset-ordering)
    - [MCU FW Update Flows](#mcu-fw-update-flows)
      - [MCU FW Boot Update](#mcu-fw-boot-update)
      - [MCU Hitless FW Update](#mcu-hitless-fw-update)
      - [MCU Warm Reset FW Update](#mcu-warm-reset-fw-update)
    - [Error Flows](#error-flows)
  - [Other requirements](#other-requirements)
- [I3C core](#i3c-core)
  - [Overview](#overview-7)
  - [Integration Considerations](#integration-considerations-1)
  - [Parameters and defines](#parameters-and-defines)
  - [Interface](#interface-3)
  - [I3C Integration Requirements](#i3c-integration-requirements)
    - [I3C AXI USER Filtering](#i3c-axi-user-filtering)
  - [Programming Sequence](#programming-sequence)
    - [Programming Sequence from AXI Side](#programming-sequence-from-axi-side)
    - [Programming Sequence from GPIO Side](#programming-sequence-from-gpio-side)
  - [How to test : Smoke \& more](#how-to-test--smoke--more-1)
- [USB2](#usb2)
  - [Overview](#overview-8)
  - [Memory Map / Address map](#memory-map--address-map)
  - [USB Integration Requirements](#usb-integration-requirements)
    - [USB Base Address Requirement](#usb-base-address-requirement)
    - [USB Endpoint SRAM Sizing](#usb-endpoint-sram-sizing)
    - [AXI Access Restrictions](#axi-access-restrictions)
    - [AXI USER Filtering](#axi-user-filtering)
    - [USB PHY Mode Selection](#usb-phy-mode-selection)
    - [USB Scan Mode](#usb-scan-mode)
    - [USB DEV0 Enable and Connect](#usb-dev0-enable-and-connect)
    - [USB Recovery Bring-up and Error Handling](#usb-recovery-bring-up-and-error-handling)
- [CDC analysis and constraints](#cdc-analysis-and-constraints)
    - [Known Issues](#known-issues)
  - [Analysis of missing synchronizers](#analysis-of-missing-synchronizers)
  - [CDC analysis conclusions](#cdc-analysis-conclusions)
  - [CDC constraints](#cdc-constraints)
- [Reset Domain Crossing](#reset-domain-crossing)
  - [Reset Architecture](#reset-architecture)
  - [Reset Domain Stamping and Constraints](#reset-domain-stamping-and-constraints)
  - [Reset Sequencing](#reset-sequencing)
  - [RDC Waivers](#rdc-waivers)
- [Synthesis](#synthesis)
  - [Netlist synthesis data](#netlist-synthesis-data)
  - [Recommended LINT rules](#recommended-lint-rules)
    - [Known Lint Issue](#known-lint-issue)
      - [Signal Width Mismatches](#signal-width-mismatches)
      - [Undriven signals](#undriven-signals)
- [Trademark Compliance](#trademark-compliance)
  - [SoC Integration Requirements](#soc-integration-requirements)
- [Terminology](#terminology)


# Scope

For Caliptra Subsystem, this document serves as a hardware integration specification. The scope of this document is to assist integrators in the integration of Caliptra Subsystem. It is not intended to serve as a hardware specification or to include micro-architectural details. This document includes Caliptra Subsystem top-level details along with parameters, defines, interfaces, memory map, programming reference, and guidelines on how to test the integration of the design.

## Document Version
<div align="center">

| Date            |   Document Version | Description       |
|-----------------|--------------------|-------------------|
| Jan 31st, 2025  |   v0p8             | Work in progress  |
| Apr 30th, 2025  |   v1p0-rc1         | Initial release candidate of Caliptra Gen 2.0 Subsystem Documents.<br>Specifications updated with:<br> - Detail on usage of all Subsystem flows such as Streaming Boot, Mailbox operation, and Debug Unlock<br> - Details on design connectivity with top-level ports<br> - Requirements and recommendations for integrators when adding Caliptra Subsystem to SoC designs  |
| Oct 12th, 2025  |   v2p1             | Final release of Caliptra Subsystem 2.1 |
| Nov 13th, 2026  |   v2.2.0-rc1       | Release candidate documentation for Caliptra Subsystem 2.2.0; see the [release notes](../Release_Notes.md) for pinned dependencies and known issues. |
| Dec 15th, 2026  |   v2.2.0           | Final release documentation for Caliptra Subsystem 2.2.0. |

</div>

## Related repositories & specifications

The components described in this document are either obtained from open-source GitHub repositories, developed from scratch, or modified versions of open-source implementations. Links to relevant documentation and GitHub sources are shared in the following table.

*Table 1: Related specification and repositories*

| IP/Block      | Code (GitHub URL)                                                         | Documentation (URL)                                                           |
|---------------|---------------------------------------------------------------------------|-------------------------------------------------------------------------------|
| Caliptra      | [GitHub - chipsalliance/Caliptra](https://github.com/chipsalliance/Caliptra)| [Caliptra Gen 2.0 Specification](https://github.com/chipsalliance/Caliptra/blob/main/doc/caliptra_20/Caliptra.md)
| Caliptra-SS   | [GitHub - chipsalliance/caliptra-ss](https://github.com/chipsalliance/caliptra-ss)| [Hardware Specification Document](./CaliptraSSHardwareSpecification.md)
| Caliptra-rtl  | [GitHub - chipsalliance/caliptra-rtl](https://github.com/chipsalliance/caliptra-rtl)      | [Caliptra RTL documentation](https://github.com/chipsalliance/caliptra-rtl/tree/main/docs) |
| Cores-VeeR    | [GitHub - chipsalliance/Cores-VeeR-EL2](https://github.com/chipsalliance/Cores-VeeR-EL2)  | [VeeR EL2 Programmer’s Reference Manual](https://chipsalliance.github.io/Cores-VeeR-EL2/html/main/docs_rendered/html/index.html) |
| I3C-Core      | [GitHub - chipsalliance/i3c-core](https://github.com/chipsalliance/i3c-core)              | [I3C core documentation](https://github.com/chipsalliance/i3c-core?tab=readme-ov-file#i3c-core) |
| Adams Bridge  | [GitHub - chipsalliance/adams-bridge](https://github.com/chipsalliance/adams-bridge)      | [Adams Bridge Documentation](https://github.com/chipsalliance/adams-bridge/tree/main/docs) |

# Overview

The Caliptra Subsystem is designed to provide a robust Root of Trust (RoT) for datacenter-class System on Chips (SoCs), including CPUs, GPUs, DPUs, and TPUs. It integrates both hardware and firmware components to deliver essential security services such as identity establishment, measured boot, and attestation. By incorporating the Caliptra Subsystem, integrators can enhance the security capabilities of their SoCs, providing a reliable RoT that meets industry standards and addresses the evolving security needs of datacenter environments.

# Caliptra Subsystem High level diagram

The following diagram provides a high-level overview of the Caliptra subsystem. It illustrates the key components and their interconnections within the system. For an in-depth understanding of the Caliptra Subystem refer to [Caliptra Subsystem Hardware Specification Document](CaliptraSSHardwareSpecification.md).


Following high-level diagram helps integrators understand the overall architecture and the relationships between different components within the Caliptra subsystem.

![Caliptra Subsystem High Level Diagram](./images/CaliptraSubsystem.png)

Caliptra Subsystem includes:

  - **Caliptra Core**: The Caliptra Core IP. For more information, see [Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT)](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html).
  - **MCU (Manufacturer Control Unit)**: A microcontroller unit that manages various control tasks within the subsystem.
  - **I3C Core**: An interface for connecting and communicating with I3C devices, which are used for providing streaming boot support and communicating with other I3C host controllers.
  - **Life Cycle Controller**: A component that manages the different stages of the subsystem's lifecycle, including initialization, operation, and shutdown.
  - **Fuse Controller (OTP)**: A one-time programmable memory controller used for storing critical configuration data and security keys.
  - **MCI (Manufacturer Control Interface (for MCU))**: Manages the communication between the processor and the memory components.
  - **Memories**: Various memory components used for storing data and instructions required by the subsystem.

# Integration Considerations

## Permitted RTL modifications
By performing these design and verification tasks, the integrator ensures that the Caliptra Subsystem is properly integrated and can function as intended within the larger system. Several files contain code that may be specific to an integrator's implementation and should be overridden. This overridable code is either configuration parameters with integrator-specific values or modules that implement process-specific functionality. Code in these files should be modified or replaced by integrators using components from the cell library of their fabrication vendor. The following table describes recommended modifications for each file.

| File | Description |
|------|------|
| [css_mcu0_dmi_jtag_to_core_sync.v](../src/riscv_core/veer_el2/rtl/design/dmi/css_mcu0_dmi_jtag_to_core_sync.v)      |Replace with a technology-specific sync cell. This synchronizer implements edge detection logic using a delayed flip flop on the output domain to produce a pulse output. Integrators must take care to ensure logical equivalence when replacing this logic with custom cells.|
|[css_mcu0_beh_lib.sv](../src/riscv_core/veer_el2/rtl/design/lib/css_mcu0_beh_lib.sv)|Replace css_mcu0_rvclkhdr/css_mcu0_rvoclkhdr with a technology-specific clock gater. Modifying this file may not be necessary if integrators override the clock gate module that is used by setting TECH_SPECIFIC_EC_RV_ICG.|
|[css_mcu0_beh_lib.sv](../src/riscv_core/veer_el2/rtl/design/lib/css_mcu0_beh_lib.sv)|Replace css_mcu0_rvsyncss (and css_mcu0_rvsyncss_fpga if the design will be implemented on an FPGA) with a technology-specific sync cell.|
|[caliptra_prim_generic_rst_mux2.sv](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/caliptra_prim_generic/rtl/caliptra_prim_generic_rst_mux2.sv)|The generic implementation behind `caliptra_prim_rst_mux2` must be replaced with an explicitly instantiated technology-specific glitchless reset mux cell. See CSS_Tech_7.|
|[css_mcu0_el2_prim_rst_mux2.sv](../src/riscv_core/veer_el2/rtl/design/lib/css_mcu0_el2_prim_rst_mux2.sv)|MCU VeeR reset-mux wrapper. Subsystem builds map its implementation to `caliptra_prim_rst_mux2`, sharing the same technology replacement as other Caliptra reset muxes. See CSS_Tech_7.|
|[usb_and_icg.sv](https://github.com/chipsalliance/usb2/blob/main/src/usb_hub_composite_device/RTL/RTL/usb_and_icg.sv)|Replace with a technology-specific clock gater. Modifying this file is not necessary if integrators define `USB_USER_AND_ICG` as the name of their clock-gate module, with ports `clk`, `clk_disable`, `te`, and `clk_cg`. `te` is an active-high test enable that forces the clock on; it is tied low in RTL and is connected by DFT scan insertion. See CSS_Tech_8.|
|[src/integration/rtl/caliptra_ss_includes.svh](../src/integration/rtl/caliptra_ss_includes.svh)|Modify the parameter `CPTRA_SS_ROM_SIZE_KB` to define the correct size of the MCU ROM in integrated design. No other parameters in this file are permitted to be modified. |

Other file modifications that are explicitly permitted are defined in [SoC Integration Requirements](#soc-integration-requirements) or, in the context of CDC analysis, in [Known Issues](#known-issues).

Subsystem builds define `css_mcu0_RV_PRIM_RST_MUX2_IMPL` as
`caliptra_prim_rst_mux2` in `caliptra_ss_includes.svh`. The MCU RTL package depends
on `caliptra_ss_top_defines` so this mapping is established before the wrapper is
compiled. MCU reset muxes therefore use the shared Caliptra implementation,
including technology selection through `CALIPTRA_PRIM_MODULE_PREFIX`; integrators
do not need a separate MCU reset-mux replacement with this default mapping.

Outside subsystem integration, the MCU wrapper retains
`css_mcu0_el2_prim_generic_rst_mux2` as its standalone fallback, not a qualified
silicon cell. An explicit `css_mcu0_RV_PRIM_RST_MUX2_IMPL` override must be defined
before compiling the wrapper and its implementation included in the build. It
must preserve the scalar `rst0_i`, `rst1_i`, `sel_i`, and `rst_o` ports and
active-low reset behavior, and meet CSS_Tech_7 independently.

Caliptra Subsystem clock gates tie their test enable low in RTL: `SE` in
`css_mcu0_rvclkhdr`/`css_mcu0_rvoclkhdr` and `te` in `usb_and_icg`.
`caliptra_icg` has no test-enable pin but is expected to be added by SOCs. DFT scan 
insertion must connect the test enable of each technology clock gate.

[MCU Core Configuration Customization](#mcu-core-configuration-customization)
[Caliptra Core RTL modifications](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#integrator-rtl-modification-requirements)

It is mandatory that any build processes used (e.g. simulation, lint, synthesis) define the Verilog macro `CALIPTRA_MODE_SUBSYSTEM`, as described in the [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md). This ensures that Caliptra provides all Subsystem-related features and configuration. Example build scripts provided in the Caliptra Subsystem repository (such as [Makefile](../tools/scripts/Makefile)) demonstrate how this might be performed.

## Prohibited RTL modifications
All modifications to Caliptra Subsystem RTL other than those explicitly mentioned above are prohibited. Caliptra Subsystem must be integrated with the source code as-is. In case any filename collisions are encountered, integrators are advised to use a synthesis flow that permits standalone or out-of-context synthesis flows on Caliptra Subsystem. Integrators must not modify Caliptra Subsystem RTL filenames, module references, function names, or any other applicable code to resolve filename collisions.

## Design Considerations

1. **Replace the AXI Interconnect**:
The subsystem utilizes an AXI-based interconnect to facilitate communication between components, with the Caliptra core connecting via an AXI interface. The integrator must replace the default AXI interconnect component with their proprietary interface. This ensures that the subsystem can communicate effectively with the rest of the subsystem components using the integrator's specific interconnect architecture.
2. **Connect the Memories**: The integrator must connect the various memory components required by the subsystem. These memory components are used for storing data and instructions necessary for the operation of the Caliptra subsystem.
3. **No Changes to Internals**: Integrators are not expected to make any changes to the internals of the design. The focus should be on ensuring proper integration and connectivity of the subsystem components.

## Verification Considerations

1. **Connect the I3C Core GPIO with I3C host driver**:
The integrator must connect the I3C core (two target I3C devices) to the appropriate driver for the GPIO pins. This connection is crucial for enabling communication with I3C devices, which are used for communication within the subsystem.

# Verification View of Caliptra Subsystem

The following block diagram shows details on verification view of Caliptra Subsystem

![alt text](./images/ValidationViewofSS.png)

## Memory Requirements

Integrators must instantiate SRAM components outside of the Caliptra Subsystem boundary (see [SRAM Implementation](#sram-implementation) for more details). SRAM wrapper logic within the Caliptra Subsystem boundary facilitates the connection to SRAM instances through memory export interfaces in the top-level port list. Integrators must connect the following memory export interfaces to the instantiated SRAM components.

**SoC Specific** in below table means the size of the memory is not fixed and can be configured based on the design requirements by integrator. The actual size will depend on the specific implementation and configuration of the Caliptra Subsystem.

| **Device**        | **Memory Name**       | **Interface**                        | **Size**                    | **Access Type** | **Description**                                                                                                                          |
|-------------------|-----------------------|--------------------------------------|-----------------------------|-----------------|------------------------------------------------------------------------------------------------------------------------------------------|
| **MCU0**          | Instruction ROM       | `mcu_rom_mem_export_if`              | SoC Specific                | Read-Only       | Stores the instructions for MCU0 execution. Write-enable (we) and write-data (wdata) signals must be left unconnected, as MCU ROM has no write support. |
| **MCU0**          | Memory Export         | `cptra_ss_mcu0_el2_mem_export`       | SoC Specific                | Read/Write      | Memory export for MCU0 access.                                                                                                           |
| **MCU0**          | Shared Memory (SRAM)  | `cptra_ss_mci_mcu_sram_req_if`       | SoC Specific                | Read/Write      | Shared memory between MCI and MCU for data storage.                                                                                      |
| **MAILBOX**       | MBOX0 Memory          | `cptra_ss_mcu_mbox0_sram_req_if`     | SoC Specific                | Read/Write      | Memory for MBOX0 communication.                                                                                                          |
| **MAILBOX**       | MBOX1 Memory          | `cptra_ss_mcu_mbox1_sram_req_if`     | SoC Specific                | Read/Write      | Memory for MBOX1 communication.                                                                                                          |
| **MCU0**          | MCU ROM Patch SRAM    | `cptra_ss_mcu_rom_patch_sram_req_if` | SoC Specific (`MCU_ROM_PATCH_SRAM_SIZE_KB`, optional) | Read/Write | Dedicated SRAM that MCU ROM loads a ROM patch into and fetches from. Not needed if `MCU_ROM_PATCH_SRAM_SIZE_KB` is 0. Writable only in TEST_LOCKED/TEST_UNLOCKED/DEV before Caliptra core first leaves reset. Without a patch, released as data memory once MCU RT FW is running. See [MCU ROM Patch SRAM](#mcu-rom-patch-sram). |
| **Caliptra Core** | ICCM, DCCM            | `cptra_ss_cptra_core_el2_mem_export` | Refer to [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md) | Read/Write      | Interface for the Instruction and Data Closely Coupled Memory (ICCM, DCCM) of the core.                                                 |
| **Caliptra Core** | Caliptra ROM          | `cptra_ss_cptra_core_imem`           | Refer to [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md) | Read-Only       | Interface for Caliptra ROM.                                                                                                              |
| **Caliptra Core** | Caliptra Mailbox SRAM | `cptra_ss_cptra_core_mbox_sram`      | Refer to [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md) | Read/Write      | Interface for Caliptra mailbox memory.                                                                                                   |
| **Caliptra Core** | Adams Bridge SRAM     | `abr_memory_export_req`              | Refer to [Adams Bridge Documentation](https://github.com/chipsalliance/adams-bridge/tree/main/docs) | Read/Write      | Interface for SRAM instantiated within Adams Bridge block.                                                                               |

# Caliptra Subsystem Top

The integration of the Caliptra Subsystem begins with the instantiation of the top-level RTL module, caliptra_ss_top.sv. This module serves as the primary entry point for the subsystem and encapsulates all the logic and components required for the functionality of the Caliptra Root of Trust (RoT). All signals must be connected based on the detailed interface and signal descriptions provided in this document. Ensure adherence to the signal direction, width, and functionality to guarantee proper integration with the host SoC.

## Parameters & Defines

File at this path in the repository includes parameters and defines for Caliptra Subsystem [src/integration/rtl/caliptra_ss_includes.svh](../src/integration/rtl/caliptra_ss_includes.svh)

The following USB parameters are set on [caliptra_ss_top](../src/integration/rtl/caliptra_ss_top.sv). DEV0 is the MCU-facing USB device controller; DEV1 is the SoC-facing USB device controller.

| Parameter | Default | Description |
|:----------|:--------|:------------|
| `USB_G_SIM_CHIRP_TIMERS` | `0` | Simulation timing option to reduce runtime of USB high-speed startup. Leave at `0` for synthesis or GLS. |
| `USB_C_DEV0_RAM_ADDRWIDTH` | `13` | Native word-address width of DEV0 packet SRAM. It addresses up to `2**USB_C_DEV0_RAM_ADDRWIDTH` 64-bit words; the default window is 8192 words (64 KiB). Physical RAM may be smaller; see [sizing](#usb-endpoint-sram-sizing). |
| `USB_C_DEV1_RAM_ADDRWIDTH` | `13` | Native word-address width of DEV1 packet SRAM. It addresses up to `2**USB_C_DEV1_RAM_ADDRWIDTH` 64-bit words; the default window is 8192 words (64 KiB). Physical RAM may be smaller; see [sizing](#usb-endpoint-sram-sizing). |
| `USB_C_DEV0_NBPHYSEP` | `28` | Number of physical endpoints for the MCU-facing DEV0 controller (excluding EP0); forwarded to the USB IP's `C_DEV0_NBPHYSEP` parameter. Must be a multiple of 2 required by USB IP. Max value: 28|
| `USB_C_DEV1_NBPHYSEP` | `28` | Number of physical endpoints for the SoC-facing DEV1 controller (excluding EP0); forwarded to the USB IP's `C_DEV1_NBPHYSEP` parameter. Must be a multiple of 2 required by USB IP. Max value: 28|
| `USB_C_HUB_FIFO_SIZE` | `196` | Number of 32-bit words in the internal Hub descriptor storage, separate from DEV0 and DEV1 packet SRAM. Supported range: 196 to 4096 words; the fixed high-speed descriptor and setup-request image requires at least 196 words. |
| `USB_COMBO_NUM_PRIV_AXI_USERS` | `4` | Number of `cptra_ss_usb_combo_priv_axi_users_i` entries; must be at least 1. See [AXI USER Filtering](#axi-user-filtering). |
| `USB_DEV1_NUM_PRIV_AXI_USERS` | `4` | Number of `cptra_ss_usb_dev1_priv_axi_users_i` entries; must be at least 1. See [AXI USER Filtering](#axi-user-filtering). |
| `CPTRA_CORE_JTAG_IDCODE` | `1` | JTAG IDCODE for Caliptra Core RISC-V. Integrators must override using product-specific value. |
| `MCU_JTAG_IDCODE`        | `1` | JTAG IDCODE for MCU RISC-V. Integrators must override using product-specific value. |
| `LCC_JTAG_IDCODE`        | `1` | JTAG IDCODE for Lifecycle Controller. Integrators must override using product-specific value. |

## Interfaces & Signals

**IMPORTANT NOTE**: Unless stated otherwise, signals are assumed to be synchronous to `cptra_ss_clk_i`.

**Table: Caliptra SS Straps**

| Facing   | Type      | width | Name                                      | Description                              |
|----------|-----------|-------|-------------------------------------------|------------------------------------------|
| External | input     | 32     | `cptra_ss_strap_mcu_lsu_axi_user_i`       | MCU LSU AXI user strap input             |
| External | input     | 32     | `cptra_ss_strap_mcu_ifu_axi_user_i`       | MCU IFU AXI user strap input             |
| External | input     | 32     | `cptra_ss_strap_mcu_sram_config_axi_user_i`       | MCU SRAM Configuration AXI user strap input.             |
| External | input     | 32     | `cptra_ss_strap_mci_soc_config_axi_user_i`       | MCI SOC Configuration AXI user strap input             |
| External | input     | 32     | `cptra_ss_strap_caliptra_dma_axi_user_i`           | Caliptra DMA AXI user strap input                 |
| External | input     | 32     | `cptra_ss_strap_mcu_reset_vector_i`       | MCU reset vector strap input             |
| External | input     | 64     | `cptra_ss_strap_caliptra_base_addr_i`     | Caliptra base address strap input        |
| External | input     | 64     | `cptra_ss_strap_mci_base_addr_i`          | MCI base address strap input             |
| External | input     | 64     | `cptra_ss_strap_usb_recovery_ifc_base_addr_i` | USB recovery-interface base address; see [Recovery Interface Base Address Straps](#recovery-interface-base-address-straps). |
| External | input     | 64     | `cptra_ss_strap_i3c_recovery_ifc_base_addr_i` | I3C recovery-interface base address; see [Recovery Interface Base Address Straps](#recovery-interface-base-address-straps). |
| External | input     | 64     | `cptra_ss_strap_otp_fc_base_addr_i`       | OTP FC base address strap input          |
| External | input     | 64     | `cptra_ss_strap_uds_seed_base_addr_i`     | UDS seed base address strap input        |
| External | input     | 32     | `cptra_ss_strap_prod_debug_unlock_auth_pk_hash_reg_bank_offset_i` | Prod debug unlock auth PK hash reg bank offset input |
| External | input     | 32     | `cptra_ss_strap_num_of_prod_debug_unlock_auth_pk_hashes_i` | Number of prod debug unlock auth PK hashes input |
| External | input     | 32     | `cptra_ss_strap_generic_0_i`              | Provides the Caliptra ROM with a 32-bit pointer that encodes the location of the fuse controller's status register and the bit position of the idle indicator. Upper 16 bits: Bit index of the IDLE_BIT_STATUS within SOC_OTP_CTRL_STATUS. Lower 16 bits: Offset address of SOC_OTP_CTRL_STATUS within the SOC_IFC_REG space, relative to SOC_OTP_CTRL_BASE_ADDR.|
| External | input     | 32     | `cptra_ss_strap_generic_1_i`              | Provides the Caliptra ROM with a 32-bit pointer to the fuse controller’s command register (CMD), enabling ROM-level control or triggering of fuse operations. |
| External | input     | 32     | `cptra_ss_strap_generic_2_i`              | Generic strap input 2                    |
| External | input     | 32     | `cptra_ss_strap_generic_3_i`              | Generic strap input 3                    |
| External | input     | 1      | `cptra_ss_debug_intent_i`                 | Physical presence bit required to initiate the debug unlock flow. For more details, refer to the [Production Debug Unlock Flow](CaliptraSSHardwareSpecification.md#production-debug-unlock-architecture) and [How does Caliptra Subsystem enable manufacturing debug mode?](CaliptraSSHardwareSpecification.md#how-does-caliptra-subsystem-enable-manufacturing-debug-mode). For SOCs that choose to use these features, this port should be connected to a GPIO|
| External | input     | 16     | `cptra_ss_strap_key_release_key_size_i`   | OCP L.O.C.K. MEK byte size. Expected to be 0x40.  |
| External | input     | 64     | `cptra_ss_strap_key_release_base_addr_i`  | OCP L.O.C.K. MEK release base address.  |
| External | input     | 1      | `cptra_ss_strap_ocp_lock_en_i`            | OCP L.O.C.K. enable. Allows OCP L.O.C.K. in progress to be set enabling hardware features specific to OCP L.O.C.K. such as AES Keyvault write path, Keyvault filtering rules, and Key Release via AXI DMA. Must be driven with a constant value 0 or 1.  |
| External | input     | 64     | `cptra_ss_strap_external_staging_area_base_addr_i`            | Base AXI address for the external staging area used by Caliptra Core FW to stage FW images due to reduced MBOX SRAM size. See [Caliptra External Staging Area](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#external-staging-area) for more details.    |

### Strap Timing Requirements

**All strap inputs listed in the table above, as well as `cptra_ss_cptra_obf_key_i`, `cptra_ss_cptra_csr_hmac_key_i`, `cptra_ss_lc_sec_volatile_raw_unlock_en_i`, `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i`, and `cptra_ss_FIPS_ZEROIZATION_PPD_i`, must be driven to their intended values and held stable before `cptra_ss_rst_b_i` is deasserted. These signals must not transition for the duration of the boot session (until the next reset assertion).**

Internally, strap values are consumed at different points during the boot sequence, all of which occur strictly *after* `cptra_ss_rst_b_i` deasserts. The internal sampling cascade is:

| Order | Internal Event | Straps Consumed |
|:------|:---------------|:----------------|
| 1 | MCI boot sequencer starts (on `cptra_ss_rst_b_i` deassertion) | `cptra_ss_lc_sec_volatile_raw_unlock_en_i`, `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i` (used combinationally in LC controller FSM during init) |
| 2 | MCI boot sequencer deasserts internal SS reset (`cptra_ss_rst_b_o`) during `BOOT_OTP_FC` state | MCI register straps latched on a 1-cycle write-enable pulse: `cptra_ss_strap_mcu_reset_vector_i`, `cptra_ss_strap_mcu_lsu_axi_user_i` (registered copy), `cptra_ss_strap_mcu_ifu_axi_user_i` (registered copy), `cptra_ss_strap_mcu_sram_config_axi_user_i`, `cptra_ss_strap_mci_soc_config_axi_user_i`, `cptra_ss_debug_intent_i`, `cptra_ss_FIPS_ZEROIZATION_PPD_i` |
| 3 | MCI boot sequencer deasserts Caliptra core reset (`cptra_ss_mci_cptra_rst_b_o`) during `BOOT_CPTRA` state | `cptra_ss_cptra_obf_key_i` (latched into internal register), `cptra_ss_cptra_csr_hmac_key_i` (latched on `cptra_noncore_rst_b` deassertion, only in `DEVICE_MANUFACTURING` lifecycle) |
| 4 | Caliptra internal boot FSM deasserts `cptra_noncore_rst_b` during `BOOT_FUSE` state | Caliptra soc_ifc register straps latched on a 1-cycle write-enable pulse (locked after `fuse_done`): `cptra_ss_strap_caliptra_base_addr_i`, `cptra_ss_strap_mci_base_addr_i`, `cptra_ss_strap_usb_recovery_ifc_base_addr_i`, `cptra_ss_strap_i3c_recovery_ifc_base_addr_i`, `cptra_ss_strap_otp_fc_base_addr_i`, `cptra_ss_strap_uds_seed_base_addr_i`, `cptra_ss_strap_caliptra_dma_axi_user_i`, `cptra_ss_strap_generic_0_i` through `cptra_ss_strap_generic_3_i`, `cptra_ss_strap_prod_debug_unlock_auth_pk_hash_reg_bank_offset_i`, `cptra_ss_strap_num_of_prod_debug_unlock_auth_pk_hashes_i`, `cptra_ss_strap_key_release_key_size_i`, `cptra_ss_strap_key_release_base_addr_i`, `cptra_ss_strap_ocp_lock_en_i`, `cptra_ss_strap_external_staging_area_base_addr_i` |

> **Security note — unregistered AXI identity straps**: `cptra_ss_strap_mcu_lsu_axi_user_i` and `cptra_ss_strap_mcu_ifu_axi_user_i` are wired **directly** (combinationally) to the MCU AXI bus `aruser`/`awuser` fields in addition to being captured into MCI registers. The combinational path means these signals are security-critical at all times — not just at the sampling edge. Toggling them during operation would corrupt in-flight AXI transactions and could bypass fuse controller access control checks that rely on AXI user identity. SoC integrators must ensure these are driven from a constant source (e.g., tied to fixed logic values or hard-strapped).

### AXI Interface (axi_if)

| Signal          | Width                  | Direction (mgr) | Direction (sub) |
|-----------------|------------------------|-----------------|-----------------|
| `araddr`        | AW                     | output          | input           |
| `arburst`       | $bits(axi_burst_e)     | output          | input           |
| `arsize`        | 3                      | output          | input           |
| `arlen`         | 8                      | output          | input           |
| `aruser`        | UW                     | output          | input           |
| `arid`          | IW                     | output          | input           |
| `arlock`        | 1                      | output          | input           |
| `arcache`       | 4                      | output          | input           |
| `arprot`        | 3                      | output          | input           |
| `arqos`         | 4                      | output          | input           |
| `arregion`      | 4                      | output          | input           |
| `arvalid`       | 1                      | output          | input           |
| `arready`       | 1                      | input           | output          |
| `rdata`         | DW                     | input           | output          |
| `rresp`         | $bits(axi_resp_e)      | input           | output          |
| `rid`           | IW                     | input           | output          |
| `ruser`         | UW                     | input           | output          |
| `rlast`         | 1                      | input           | output          |
| `rvalid`        | 1                      | input           | output          |
| `rready`        | 1                      | output          | input           |
| `awaddr`        | AW                     | output          | input           |
| `awburst`       | $bits(axi_burst_e)     | output          | input           |
| `awsize`        | 3                      | output          | input           |
| `awlen`         | 8                      | output          | input           |
| `awuser`        | UW                     | output          | input           |
| `awid`          | IW                     | output          | input           |
| `awlock`        | 1                      | output          | input           |
| `awcache`       | 4                      | output          | input           |
| `awprot`        | 3                      | output          | input           |
| `awqos`         | 4                      | output          | input           |
| `awregion`      | 4                      | output          | input           |
| `awvalid`       | 1                      | output          | input           |
| `awready`       | 1                      | input           | output          |
| `wdata`         | DW                     | output          | input           |
| `wstrb`         | DW/8                   | output          | input           |
| `wuser`         | UW                     | output          | input           |
| `wvalid`        | 1                      | output          | input           |
| `wready`        | 1                      | input           | output          |
| `wlast`         | 1                      | output          | input           |
| `bresp`         | $bits(axi_resp_e)      | input           | output          |
| `bid`           | IW                     | input           | output          |
| `buser`         | UW                     | input           | output          |
| `bvalid`        | 1                      | input           | output          |
| `bready`        | 1                      | output          | input           |


### Caliptra Subsystem Top Interface & Signals

Widths are in bits. `$bits(type)` gives the width of the RTL type. Interface widths are `na` because each member has its own width. The linked memory-interface types define member widths and directions.

| Facing   | Type      | width | Signal or Interface Name             | Description                              |
|:---------|:----------|:------|:-------------------------------------|:-----------------------------------------|
| External | input     | 1     | `cptra_ss_clk_i`                     | Caliptra subsystem clock input           |
| External | input     | 1     | `cptra_ss_pwrgood_i`                 | Power good signal input                  |
| External | input     | 1     | `cptra_ss_rst_b_i`                   | Reset signal input, active low           |
| External | input     | 1     | `cptra_ss_mci_cptra_rst_b_i`         | Reset signal input for Caliptra Core, active low. See [Caliptra Core Reset Control](#caliptra-core-reset-control) for more details          |
| External | output    | 1     | `cptra_ss_mci_cptra_rst_b_o`         | Reset signal output from MCI for Caliptra Core, active low. See [Caliptra Core Reset Control](#caliptra-core-reset-control) for more details          |
| External | input     | 1     | `cptra_ss_mcu_rst_b_i`         | Reset signal input for MCU, active low. See [MCU Reset Control](#mcu-reset-control) for more details          |
| External | output    | 1     | `cptra_ss_mcu_rst_b_o`         | Reset signal output for MCU, active low. See [MCU Reset Control](#mcu-reset-control) for more details          |
| External | output    | 1     | `cptra_ss_warm_reset_rdc_clk_dis_o`         | Clock disable for warm reset. Used to disable `cptra_ss_rdc_clk_cg_o` and `cptra_ss_mcu_clk_cg_o` clocks. Asserted a few clock cycles after `cptra_ss_rst_b_i` asserted and before `cptra_ss_rst_b_o` asserted. Deasserted a few clock cycles after `cptra_ss_rst_b_i` deasserted.    |
| External | output    | 1     | `cptra_ss_early_warm_reset_warn_o`         | Early reset warn used to change security related signals to a safe value before reset is asserted. Needed since Caliptra Core clock gating is slightly after MCI clock gating/reset assertion. Example is the security_state fed from MCI to Caliptra Core. |
| External | output    | 1     | `cptra_ss_mcu_fw_update_rdc_clk_dis_o`         | Clock disable for MCU reset. Used to disable `cptra_ss_mcu_clk_cg_o` clock. Asserted a few clock cycles before `cptra_ss_mcu_rst_b_o` is asserted. Deasserted when MCI boot sequencer switches out of `BOOT_RST_MCU` state.  |
| External | output    | 1     | `cptra_ss_rdc_clk_cg_o`              | Caliptra subsystem clock gated clock for RDC. [Clock Control](#clock)         |
| External | output    | 1     | `cptra_ss_mcu_clk_cg_o`              | MCU clock gated clock for RDC. [Clock Control](#clock)         |
| External | output    | 1     | `cptra_ss_rst_b_o`                   | Caliptra subsystem reset aligned for RDC crossing [Reset Control](#reset)         |
| External | axi_if    | na    | `cptra_ss_cptra_core_s_axi_if_w_sub`       | Caliptra core AXI write sub-interface          |
| External | axi_if    | na    | `cptra_ss_cptra_core_s_axi_if_r_sub`       | Caliptra core AXI read sub-interface          |
| External | axi_if    | na    | `cptra_ss_cptra_core_m_axi_if_w_mgr`       | Caliptra core AXI write manager interface      |
| External | axi_if    | na    | `cptra_ss_cptra_core_m_axi_if_r_mgr`       | Caliptra core AXI read manager interface      |
| External | axi_if    | na    | `cptra_ss_mci_s_axi_if_w_sub`              | Caliptra Subsystem MCI AXI write sub-interface |
| External | axi_if    | na    | `cptra_ss_mci_s_axi_if_r_sub`              | Caliptra Subsystem MCI AXI read sub-interface |
| External | axi_if    | na    | `cptra_ss_mcu_rom_s_axi_if_w_sub`          | Caliptra Subsystem MCU ROM AXI write sub-interface. Writes to MCU ROM are not supported, this interface shall be left unconnected from AXI interconnect and tied to 0-value inputs. |
| External | axi_if    | na    | `cptra_ss_mcu_rom_s_axi_if_r_sub`          | Caliptra Subsystem MCU ROM AXI read sub-interface |
| External | axi_if    | na    | `cptra_ss_mcu_lsu_m_axi_if_w_mgr`          | Caliptra Subsystem MCU LSU AXI write manager interface |
| External | axi_if    | na    | `cptra_ss_mcu_lsu_m_axi_if_r_mgr`          | Caliptra Subsystem MCU LSU AXI read manager interface |
| External | axi_if    | na    | `cptra_ss_mcu_ifu_m_axi_if_w_mgr`          | Caliptra Subsystem MCU IFU AXI write manager interface |
| External | axi_if    | na    | `cptra_ss_mcu_ifu_m_axi_if_r_mgr`          | Caliptra Subsystem MCU IFU AXI read manager interface |
| External | axi_if    | na    | `cptra_ss_mcu_sb_m_axi_if_w_mgr`           | Caliptra Subsystem MCU System Bus AXI write manager interface |
| External | axi_if    | na    | `cptra_ss_mcu_sb_m_axi_if_r_mgr`           | Caliptra Subsystem MCU System Bus AXI read manager interface |
| External | axi_if    | na    | `cptra_ss_i3c_s_axi_if_w_sub`              | Caliptra Subsystem I3C AXI write sub-interface |
| External | axi_if    | na    | `cptra_ss_i3c_s_axi_if_r_sub`              | Caliptra Subsystem I3C AXI read sub-interface |
| External | axi_if    | na    | `cptra_ss_usb_combo_s_axi_if_w_sub`    | Write access to DEV0 CSRs, Recovery registers, and Hub control/descriptor storage. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_combo_s_axi_if_r_sub`    | Read access to DEV0 CSRs, Recovery registers, and Hub control/descriptor storage. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev0_mem_s_axi_if_w_sub` | Write access to DEV0 packet SRAM. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev0_mem_s_axi_if_r_sub` | Read access to DEV0 packet SRAM. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev1_csr_s_axi_if_w_sub` | Write access to DEV1 control and status registers. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev1_csr_s_axi_if_r_sub` | Read access to DEV1 control and status registers. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev1_mem_s_axi_if_w_sub` | Write access to DEV1 packet SRAM. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | axi_if    | na    | `cptra_ss_usb_dev1_mem_s_axi_if_r_sub` | Read access to DEV1 packet SRAM. [USB Integration Requirements](#usb-integration-requirements) apply. |
| External | input     | 1     | `cptra_ss_usb_combo_enable_axi_user_filtering_i` | Active-high AXI USER filter enable for the Combo and DEV0 memory interfaces; see [hardware filter behavior](CaliptraSSHardwareSpecification.md#axi-user-filtering). |
| External | input     | 32 bits per entry; `USB_COMBO_NUM_PRIV_AXI_USERS` entries | `cptra_ss_usb_combo_priv_axi_users_i` | AXI USER values allowed on the Combo and DEV0 memory interfaces; see [hardware matching semantics](CaliptraSSHardwareSpecification.md#axi-user-filtering). |
| External | input     | 1     | `cptra_ss_usb_dev1_enable_axi_user_filtering_i` | Active-high AXI USER filter enable for the DEV1 CSR and DEV1 memory interfaces; see [hardware filter behavior](CaliptraSSHardwareSpecification.md#axi-user-filtering). |
| External | input     | 32 bits per entry; `USB_DEV1_NUM_PRIV_AXI_USERS` entries | `cptra_ss_usb_dev1_priv_axi_users_i` | AXI USER values allowed on the DEV1 CSR and DEV1 memory interfaces; see [hardware matching semantics](CaliptraSSHardwareSpecification.md#axi-user-filtering). |
| External | input     | `$bits(axi_struct_pkg::axi_wr_req_t)` | `cptra_ss_lc_axi_wr_req_i`           | LC controller AXI write request input    |
| External | output    | `$bits(axi_struct_pkg::axi_wr_rsp_t)` | `cptra_ss_lc_axi_wr_rsp_o`           | LC controller AXI write response output  |
| External | input     | `$bits(axi_struct_pkg::axi_rd_req_t)` | `cptra_ss_lc_axi_rd_req_i`           | LC controller AXI read request input     |
| External | output    | `$bits(axi_struct_pkg::axi_rd_rsp_t)` | `cptra_ss_lc_axi_rd_rsp_o`           | LC controller AXI read response output   |
| External | input     | 128   | `cptra_ss_raw_unlock_token_hashed_i` | Hashed token for RAW unlock              |
| External | input     | `$bits(axi_struct_pkg::axi_wr_req_t)` | `cptra_ss_otp_core_axi_wr_req_i`     | OTP controller AXI write request input   |
| External | output    | `$bits(axi_struct_pkg::axi_wr_rsp_t)` | `cptra_ss_otp_core_axi_wr_rsp_o`     | OTP controller AXI write response output |
| External | input     | `$bits(axi_struct_pkg::axi_rd_req_t)` | `cptra_ss_otp_core_axi_rd_req_i`     | OTP controller AXI read request input    |
| External | output    | `$bits(axi_struct_pkg::axi_rd_rsp_t)` | `cptra_ss_otp_core_axi_rd_rsp_o`     | OTP controller AXI read response output  |
| External | input     | 256   | `cptra_ss_cptra_obf_key_i`           | Caliptra core obfuscation key input      |
| External | input     | `32 * CLP_CSR_HMAC_KEY_DWORDS` | `cptra_ss_cptra_csr_hmac_key_i` | Caliptra core CSR HMAC key; 16 32-bit words by default. |
| External | input     | 1     | `cptra_ss_cptra_core_jtag_tck_i`     | JTAG clock input                         |
| External | input     | 1     | `cptra_ss_cptra_core_jtag_tms_i`     | JTAG TMS input                           |
| External | input     | 1     | `cptra_ss_cptra_core_jtag_tdi_i`     | JTAG TDI input                           |
| External | input     | 1     | `cptra_ss_cptra_core_jtag_trst_n_i`  | JTAG reset input, active low             |
| External | output    | 1     | `cptra_ss_cptra_core_jtag_tdo_o`     | JTAG TDO output                          |
| External | output    | 1     | `cptra_ss_cptra_core_jtag_tdoEn_o`   | JTAG TDO enable output                   |
| External | output    | 125   | `cptra_ss_cptra_generic_fw_exec_ctrl_o` | Generic firmware execution control output |
| External | output    | 1     | `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_o` | Generic firmware execution control bit 2 from Caliptra output |
| External | input    | 1     | `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i` | Generic firmware execution control bit 2 for MCU input |
| External | output    | 1     | `cptra_ss_all_error_fatal_o` | Caliptra SS fatal error |
| External | output    | 1     | `cptra_ss_all_error_non_fatal_o` | Caliptra SS non-fatal error |
| External | input     | `$bits(jtag_pkg::jtag_req_t)` | `cptra_ss_lc_ctrl_jtag_i`            | LC controller JTAG request input         |
| External | output    | `$bits(jtag_pkg::jtag_rsp_t)` | `cptra_ss_lc_ctrl_jtag_o`            | LC controller JTAG response output       |
| External | [el2_mem_if.veer_sram_src](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/riscv_core/veer_el2/rtl/lib/el2_mem_if.sv) | na | `cptra_ss_cptra_core_el2_mem_export` | Caliptra core EL2 memory export interface |
| External | [abr_mem_if.req](https://github.com/chipsalliance/adams-bridge/blob/main/src/abr_top/rtl/abr_mem_if.sv) | na | `abr_memory_export_req` | Adams Bridge SRAM interface. |
| External | [axi_mem_if.request](../src/axi_mem/rtl/axi_mem_if.sv) | na | `mcu_rom_mem_export_if` | MCU ROM memory export interface. Write-enable (we) and write-data (wdata) signals must be left unconnected, as MCU ROM has no write support. |
| External | output    | 1     | `cptra_ss_cptra_core_mbox_sram_cs_o` | Mailbox SRAM chip select output          |
| External | output    | 1     | `cptra_ss_cptra_core_mbox_sram_we_o` | Mailbox SRAM write enable output         |
| External | output    | `CPTRA_MBOX_ADDR_W` | `cptra_ss_cptra_core_mbox_sram_addr_o` | Mailbox SRAM address output |
| External | output    | `CPTRA_MBOX_DATA_AND_ECC_W` | `cptra_ss_cptra_core_mbox_sram_wdata_o` | Mailbox SRAM write data output |
| External | input     | `CPTRA_MBOX_DATA_AND_ECC_W` | `cptra_ss_cptra_core_mbox_sram_rdata_i` | Mailbox SRAM read data input |
| External | output    | 1     | `cptra_ss_cptra_core_imem_cs_o`      | Instruction memory chip select output    |
| External | output    | `CALIPTRA_IMEM_ADDR_WIDTH` | `cptra_ss_cptra_core_imem_addr_o` | Instruction memory address output |
| External | input     | `CALIPTRA_IMEM_DATA_WIDTH` | `cptra_ss_cptra_core_imem_rdata_i` | Instruction memory read data input |
| External | input     | 1     | `cptra_ss_cptra_core_bootfsm_bp_i`   | Boot FSM breakpoint input                |
| External | output    | 1     | `cptra_ss_cptra_core_etrng0_req_o`   | External TRNG request output for physical noise source 0 (primary) |
| External | output    | 1     | `cptra_ss_cptra_core_etrng1_req_o`   | External TRNG request output for physical noise source 1 (secondary). Asserted only while `cptra_ss_cptra_core_itrng1_en_i` is set |
| External | input     | 4     | `cptra_ss_cptra_core_itrng0_data_i`  | Internal TRNG data input, physical noise source 0 |
| External | input     | 1     | `cptra_ss_cptra_core_itrng0_valid_i` | Internal TRNG valid input, physical noise source 0 |
| External | input     | 4     | `cptra_ss_cptra_core_itrng1_data_i`  | Internal TRNG data input, physical noise source 1. May be tied to 0 when `cptra_ss_cptra_core_itrng1_en_i` is 0 |
| External | input     | 1     | `cptra_ss_cptra_core_itrng1_valid_i` | Internal TRNG valid input, physical noise source 1. May be tied to 0 when `cptra_ss_cptra_core_itrng1_en_i` is 0 |
| External | input     | 1     | `cptra_ss_cptra_core_itrng1_en_i`    | Enables the secondary noise source (dual-iTRNG). 1: the Caliptra core `entropy_combiner` seeds CSRNG with `SHA3-384(ES0\|\|ES1)`. 0: single-source bypass, source 1 unused. Tie to 0 to retain single-iTRNG behavior |
| External | [mci_mcu_sram_if.request](../src/mci/rtl/mci_mcu_sram_if.sv) | na | `cptra_ss_mci_mcu_sram_req_if` | MCI MCU SRAM request interface |
| External | [mci_mcu_sram_if.request](../src/mci/rtl/mci_mcu_sram_if.sv) | na | `cptra_ss_mcu_mbox0_sram_req_if` | MCI mailbox 0 SRAM request interface |
| External | [mci_mcu_sram_if.request](../src/mci/rtl/mci_mcu_sram_if.sv) | na | `cptra_ss_mcu_mbox1_sram_req_if` | MCI mailbox 1 SRAM request interface |
| External | [mci_mcu_sram_if.request](../src/mci/rtl/mci_mcu_sram_if.sv) | na | `cptra_ss_mcu_rom_patch_sram_req_if` | MCI MCU ROM patch SRAM request interface |
| External | output    | 1     | `cptra_ss_soc_mcu_mbox0_data_avail`  | MCU Mailbox0 data available output            |
| External | output    | 1     | `cptra_ss_soc_mcu_mbox1_data_avail`  | MCU Mailbox1 data available output            |
| External | [css_mcu0_el2_mem_if.veer_sram_icache_src](../src/riscv_core/veer_el2/rtl/design/lib/css_mcu0_el2_mem_if.sv) | na | `cptra_ss_mcu0_el2_mem_export` | MCU0 EL2 memory export interface |
| External | input | `pt.PIC_TOTAL_INT - VEER_INTR_EXT_LSB + 1` | `cptra_ss_mcu_ext_int` | External MCU interrupts; default range `[255:6]`. See [MCU External Interrupt Connections](#mcu-external-interrupt-connections). |
| External | input     | 64    | `cptra_ss_usb_dev0_mem_q_i` | Data read from DEV0 SRAM. |
| External | output    | 64    | `cptra_ss_usb_dev0_mem_d_o` | Data to write to DEV0 SRAM. |
| External | output    | 1     | `cptra_ss_usb_dev0_mem_cs_o` | DEV0 SRAM chip select. |
| External | output    | `USB_C_DEV0_RAM_ADDRWIDTH` | `cptra_ss_usb_dev0_mem_a_o` | DEV0 SRAM word address. |
| External | output    | 1     | `cptra_ss_usb_dev0_mem_web_out_o` | DEV0 SRAM write enable, active low. |
| External | output    | 64    | `cptra_ss_usb_dev0_mem_bsel_o` | DEV0 SRAM per-bit write mask, not a byte mask. |
| External | input     | 64    | `cptra_ss_usb_dev1_mem_q_i` | Data read from DEV1 SRAM. |
| External | output    | 64    | `cptra_ss_usb_dev1_mem_d_o` | Data to write to DEV1 SRAM. |
| External | output    | 1     | `cptra_ss_usb_dev1_mem_cs_o` | DEV1 SRAM chip select. |
| External | output    | `USB_C_DEV1_RAM_ADDRWIDTH` | `cptra_ss_usb_dev1_mem_a_o` | DEV1 SRAM word address. |
| External | output    | 1     | `cptra_ss_usb_dev1_mem_web_out_o` | DEV1 SRAM write enable, active low. |
| External | output    | 64    | `cptra_ss_usb_dev1_mem_bsel_o` | DEV1 SRAM per-bit write mask, not a byte mask. |
| External | output    | 1     | `cptra_ss_usb_dev1_irq_o` | DEV1 interrupt request. Connect to the SoC interrupt controller. |
| External | output    | 1     | `cptra_ss_usb_dev1_fiq_o` | DEV1 fast interrupt request. Connect to the SoC interrupt controller. |
| External | output    | 1     | `cptra_ss_usb_recovery_payload_available_o` | USB Recovery batch-available indication. |
| External | input     | 1     | `cptra_ss_usb_recovery_payload_available_i` | USB Recovery batch-available indication to Caliptra DMA. |
| External | output    | 1     | `cptra_ss_usb_recovery_image_activated_o` | USB Recovery image-activation request indication. |
| External | input     | 1     | `cptra_ss_usb_recovery_image_activated_i` | USB Recovery image-activation request indication to Caliptra DMA. |
| External | input     | 1 | `cptra_ss_usb_utmi_clk_i` | Clock from the PHY for the UTMI interface, separate from `cptra_ss_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_utmi_clk_lock_i` | PHY clock-status input indicating that the UTMI clock is stable; not a UTMI-clocked data signal. Tie to `1'b1` if the PHY does not provide a clock-lock signal. While scan mode is low, a low value asynchronously asserts the UTMI clock-gate disable, and the gate closes in the next low phase of `cptra_ss_usb_utmi_clk_i`. Re-enable is synchronized internally to `cptra_ss_usb_utmi_clk_i`. **Clock:** asynchronous. |
| External | input     | 8 | `cptra_ss_usb_utmi_rxdata_i` | Received data from the PHY. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_utmi_rxvalid_i` | The PHY is presenting valid received data. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_utmi_rxactive_i` | The PHY is receiving a packet. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_utmi_rxerror_i` | The PHY detected a receive error. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 8 | `cptra_ss_usb_utmi_txdata_o` | Data for the PHY to transmit. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_utmi_txvalid_o` | The controller is presenting valid transmit data. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_utmi_txready_i` | The PHY can accept transmit data. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_utmi_reset_o` | Reset control for the PHY, generated on the subsystem clock rather than the UTMI clock. The SoC or PHY is responsible for synchronizing it into the PHY clock domain if the PHY requires it. **Clock:** `cptra_ss_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_utmi_suspendm_o` | Suspend/wakeup control for the PHY; can change while the PHY clock is stopped. The PHY must treat it as asynchronous. **Clock:** asynchronous. |
| External | output    | 1 | `cptra_ss_usb_utmi_xcvrselect_o` | Selects the PHY transceiver speed. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_utmi_termselect_o` | Selects the PHY bus termination. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 2 | `cptra_ss_usb_utmi_opmode_o` | Selects the PHY operating mode. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 2 | `cptra_ss_usb_utmi_linestate_i` | USB data-line state reported by the PHY, sampled during active operation; also used for wake detection while the UTMI clock is stopped. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | output    | 4 | `cptra_ss_usb_utmi_vcontrol_o` | PHY-specific control value. Connect to the PHY vendor-control input. Driven from a `cptra_ss_clk_i` register. It is held stable while `cptra_ss_usb_utmi_vcontrolloadm_o` is low. The SoC or PHY is responsible for synchronizing it into the PHY clock domain if the PHY requires it. **Clock:** `cptra_ss_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_utmi_vcontrolloadm_o` | Tells the PHY when to load the vendor-control value. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 8 | `cptra_ss_usb_utmi_vstatus_i` | PHY-specific status from the PHY vendor-status output. **Clock:** `cptra_ss_usb_utmi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_ulpi_clk_i` | Clock from the PHY for the ULPI interface. |
| External | input     | 8 | `cptra_ss_usb_ulpi_rxdata_i` | Data sampled from the ULPI data pins during active operation; also carries asynchronous line-state/wakeup indications in low-power mode. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | output    | 8 | `cptra_ss_usb_ulpi_txdata_o` | Data to drive onto the ULPI data pins. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_ulpi_txenable_o` | Output enable for the ULPI data-pin drivers. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_ulpi_dir_i` | PHY direction signal indicating who drives the shared data bus during active operation; also used in low-power wake detection. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | output    | 1 | `cptra_ss_usb_ulpi_stp_o` | Stop signal from the controller to the PHY during active operation; also used to request wakeup while the ULPI clock is stopped. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_ulpi_nxt_i` | PHY handshake signal for transferring the next data byte. **Clock:** `cptra_ss_usb_ulpi_clk_i`. |
| External | input     | 1 | `cptra_ss_usb_USB_VBus_i` | Indicates that USB VBus power is present. Connect to the VBus detector. Synchronized internally for VBUS debounce. In UTMI mode, it is also used directly as an asynchronous clock wake-up request. **Clock:** asynchronous. |
| External | output    | 1 | `cptra_ss_usb_frametoggle_o` | USB frame/microframe timing toggle. Toggles every 1 ms at full speed or 125 us at high speed. If SOF is not seen, a timer will force the signal to toggle. **Clock:** `cptra_ss_usb_utmi_clk_i` (`cptra_ss_usb_ulpi_clk_i` in ULPI mode). |
| External | input     | 64    | `cptra_ss_mci_generic_input_wires_i` | Generic input wires for MCI              |
| External | input     | 1     | `cptra_ss_mcu_no_rom_config_i`       | No ROM configuration input               |
| External | input     | 1     | `cptra_ss_mci_boot_seq_brkpoint_i`   | MCI boot sequence breakpoint input       |
| External | input     | 1     | `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i`     | Allow RMA or SCRAP on PPD input                   |
| External | input     | 1     | `cptra_ss_FIPS_ZEROIZATION_PPD_i`    | Zeroization request with PPD input. If FIPS zeroization flow is required, it shall be set before Caliptra SS is out of reset.       |
| External |input      |   1   | `cptra_ss_lc_sec_volatile_raw_unlock_en_i`        | Enables Volatile TEST_UNLOCKED0 state transition infra (see [Volatile-Unlock](./CaliptraSSHardwareSpecification.md#exception-non-volatile-debugging-infrastructure-and-initial-raw-state-operations))|
| External | output    | 1     | `cptra_ss_dbg_manuf_enable_o`    | Indication that the debug is unlocked for manufacturing state and this is set by Caliptra Core        |
| External | output    | 64    | `cptra_ss_cptra_core_soc_prod_dbg_unlock_level_o`    | Indication that the debug is unlocked for production state. Each bit represents a debug level. Currently, 8-bit is supported with Caliptra ROM |
| External | output    | `$bits(lc_ctrl_state_pkg::lc_state_e)` | `caliptra_ss_life_cycle_steady_state_o` | Life-cycle state from the fuse macro; 320 bits by default. |
| External | output  | 1     | `caliptra_ss_otp_state_valid_o`              | One-bit valid indicator for the broadcast life-cycle state (`caliptra_ss_life_cycle_steady_state_o`).                                |
| External | output | 1 | `caliptra_ss_volatile_raw_unlock_success_o` | Asserted when the life-cycle controller grants the volatile-unlock state and remains asserted until the next power-cycle. This transition bypasses the fuse macro, so `caliptra_ss_life_cycle_steady_state_o` and `caliptra_ss_otp_state_valid_o` do not reflect it. |
| External | output | 1 | `cptra_ss_otp_dft_en_o` | Fuse macro wrapper DFT enable. High only when the OTP life cycle state is valid, the Life Cycle Controller DFT enable is `On`, and the steady-state life cycle is not `RMA`. Gates debug of the non-secret fuse macro wrapper logic only; it provides no path to scan the secret partitions. See [FC Macro Test Interface](#fc-macro-test-interface). |
| External | output    | `$bits(lc_ctrl_pkg::lc_tx_t)` | `cptra_ss_lc_escalate_en_o` | Life-cycle controller signal indicating that escalation is enabled at LCC and FC |
| External | output    | `$bits(lc_ctrl_pkg::lc_tx_t)` | `cptra_ss_lc_check_byp_en_o` | Life-cycle controller signal that bypasses the fuse controller's life-cycle partition consistency checks during a life-cycle transition. Not related to the clock switch. |
| External | output | `$bits(lc_ctrl_pkg::lc_tx_t)` | `cptra_ss_lc_clk_byp_req_o` | Encoded clock-bypass request to the SoC. |
| External | input | `$bits(lc_ctrl_pkg::lc_tx_t)` | `cptra_ss_lc_clk_byp_ack_i` | Encoded clock-bypass acknowledgment from the SoC. |
| External | input | 1 | `cptra_ss_lc_ctrl_scan_rst_ni_i` | LC controller scan reset, active low. |
| External | input | 1 | `cptra_ss_lc_esclate_scrap_state0_i` | SCRAP escalation input 0. |
| External | input | 1 | `cptra_ss_lc_esclate_scrap_state1_i` | SCRAP escalation input 1. |
| External | output | 1 | `cptra_ss_soc_dft_en_o` | DFT enable for the SoC. |
| External | output | 1 | `cptra_ss_soc_hw_debug_en_o` | Hardware debug enable for the SoC. |
| External | input | `$bits(otp_ctrl_pkg::prim_generic_otp_outputs_t)` | `cptra_ss_fuse_macro_outputs_i` | Response from the fuse macro. |
| External | output | `$bits(otp_ctrl_pkg::prim_generic_otp_inputs_t)` | `cptra_ss_fuse_macro_inputs_o` | Request to the fuse macro. |
| External | output    | 64    | `cptra_ss_mci_generic_output_wires_o` | Generic output wires for MCI            |
| External | input     | 1     | `cptra_ss_mcu_jtag_tck_i`            | MCU JTAG clock input                     |
| External | input     | 1     | `cptra_ss_mcu_jtag_tms_i`            | MCU JTAG TMS input                       |
| External | input     | 1     | `cptra_ss_mcu_jtag_tdi_i`            | MCU JTAG TDI input                       |
| External | input     | 1     | `cptra_ss_mcu_jtag_trst_n_i`         | MCU JTAG reset input, active low         |
| External | output    | 1     | `cptra_ss_mcu_jtag_tdo_o`            | MCU JTAG TDO output                      |
| External | output    | 1     | `cptra_ss_mcu_jtag_tdoEn_o`          | MCU JTAG TDO enable output               |
| External | input     | 1     | `cptra_ss_i3c_scl_i`                 | I3C clock input                          |
| External | input     | 1     | `cptra_ss_i3c_sda_i`                 | I3C data input                           |
| External | output    | 1     | `cptra_ss_i3c_scl_o`                 | I3C clock output                         |
| External | output    | 1     | `cptra_ss_i3c_sda_o`                 | I3C data output                          |
| External | output    | 1     | `cptra_ss_i3c_scl_oe`                | I3C clock output enable                  |
| External | output    | 1     | `cptra_ss_i3c_sda_oe`                | I3C data output  enable                  |
| External | input     | 1     | `cptra_i3c_axi_user_id_filtering_enable_i` | I3C AXI user filtering enable (active high)     |
| External | output    | 1     | `cptra_ss_sel_od_pp_o`               | Select open-drain push-pull output       |
| External | output    | 1     | `cptra_ss_i3c_recovery_payload_available_o`              | I3C indicates recovery payload is available.                    |
| External | input     | 1     | `cptra_ss_i3c_recovery_payload_available_i`              | I3C indication to Caliptra Core that a recovery payload is available.                   |
| External | output    | 1     | `cptra_ss_i3c_recovery_image_activated_o`                | I3C Recovery image-activation request indication.                  |
| External | input     | 1     | `cptra_ss_i3c_recovery_image_activated_i`                | I3C Recovery image-activation request indication to Caliptra Core.                   |
| External | input     | 64    | `cptra_ss_cptra_core_generic_input_wires_i` | Generic input wires for Caliptra core |
| External | output    | 64    | `cptra_ss_cptra_core_generic_output_wires_o` | Generic output wires for Caliptra core. |
| External | input     | 1     | `cptra_ss_cptra_core_scan_mode_i`    | Caliptra core and USB scan mode input. See [USB Scan Mode](#usb-scan-mode) for its USB effects. |
| External | input     | 1     | `cptra_ss_usb_scan_pie_clk_sel_i`    | USB PIE clock select while `cptra_ss_cptra_core_scan_mode_i` is high: `0` selects `cptra_ss_usb_utmi_clk_i`, `1` selects `cptra_ss_usb_ulpi_clk_i`. Ignored while scan mode is low. See [USB Scan Mode](#usb-scan-mode). Not synchronized internally; must be held static. **Clock:** asynchronous. |
| External | output    | 1     | `cptra_error_fatal`                  | Fatal error output                       |
| External | output    | 1     | `cptra_error_non_fatal`              | Non-fatal error output                   |
| External | output    | 1     | `cptra_ss_mcu_halt_status_o`         | MCU halt status                          |
| External | input     | 1     | `cptra_ss_mcu_halt_status_i`         | MCU halt status input used by MCI        |
| External | output    | 1     | `cptra_ss_mcu_halt_ack_o`            | MCU halt ack                             |
| External | input     | 1     | `cptra_ss_mcu_halt_ack_i`            | MCU halt ack input used by MCI           |
| External | output    | 1     | `cptra_ss_mcu_halt_req_o`            | MCU halt request                         |

## Integration Requirements

### Clock

Supported clock frequencies:

| Clock | SoC uses I3C | SoC does not use I3C |
| :-- | :-- | :-- |
| `cptra_ss_clk_i` | 333 MHz minimum* | 60 MHz minimum |
| `cptra_ss_usb_utmi_clk_i` | 60 MHz | 60 MHz |
| `cptra_ss_usb_ulpi_clk_i` | 60 MHz | 60 MHz |

\* See the I3C requirements under `cptra_ss_clk_i` below.

Caliptra Subsystem synthesis closed timing at 400 MHz. See [Synthesis](#synthesis).

The `cptra_ss_clk_i` signal is the primary clock input for the Caliptra Subsystem.

  - **Signal Name** `cptra_ss_clk_i`
  - **Required Frequency** 333* MHz minimum if the SoC uses I3C. 60 MHz minimum if the SoC does not use I3C.
    - Without I3C, 60 MHz is the minimum frequency required for the subsystem to keep up with USB traffic.
    - I3C core imposes requirement for minimum operating clock frequency set to 333 MHz or higher to meet 12ns tSCO timing.
      - 333 MHz was calculated assuming SCL PAD -> D and SDA Q -> PAD timing is 0. SOCs with large timing delays might need to run at a faster clock frequency to meet tSCO timing of 12ns. 
    - SoCs that run Caliptra lower than 333 MHz will limit the max I3C SCL frequency. See [I3C Phy Spec](https://chipsalliance.github.io/i3c-core/phy.html#clock-synchronization-5-1-7) for more details.
    - Previous I3C Core releases permitted use of a 170 MHz clock as part of a faulty configuration that involved disabling input synchronizers. This configuration produces CDC violations and is no longer permitted. If integrators follow the requirement for 333MHz clock and do not disable synchronizers, CDC in the phy is clean. The following issues include discussion about the CDC violations from the invalid configuration:
       - [I3C Repo CDC Issue](https://github.com/chipsalliance/i3c-core/issues/72)
       - [Caliptra-SS Repo I3C CDC Issue](https://github.com/chipsalliance/caliptra-ss/issues/777) 
  - **Clock Source** Must be derived from the SoC’s clock generation module or a stable on-die oscillator.
  - **Integration Notes**
     1. Verify that the SoC or system-level clock source provides a stable clock.
     2. The clock signal must be properly buffered if necessary to meet the subsystem's setup and hold timing requirements.
     3. If a different frequency is required, ensure that a clock divider or PLL is used to generate clock before connection.

The `cptra_ss_rdc_clk_cg_o` output clock is a clock gated version of `cptra_ss_clk_i`. It is clock gated whenever `cptra_ss_rst_b` is asserted to avoid RDC issues from the warm reset domain to the cold reset domain/memories.

  - **Signal Name** `cptra_ss_rdc_clk_cg_o`
  - **Required Frequency** Same as `cptra_ss_clk_i`.
  - **Clock Source** Caliptra SS MCI clock gater
  - **Integration Notes**
     1. Gated a few clock cycles before `cptra_ss_rst_b_o` asserted and remains gated until reset is deasserted.
     2. MCU SRAM and MCU MBOX memories were RDC verified with `cptra_ss_rdc_clk_cg_o` as the clock source. Integrators should use this as the clock source for MCU SRAM and MCU MBOX to avoid RDC issues; a different clock source may be used during SRAM initialization if it provides equivalent reset-domain crossing safety.
     3. Clock gating controlled by `cptra_ss_warm_reset_rdc_clk_dis_o`.
     4. Any SOC logic on a deeper reset domain than CSS can use this clock to resolve RDC issues.

The `cptra_ss_mcu_clk_cg_o` output clock is a gated version of `cptra_ss_clk_i`. It is gated whenever `cptra_ss_mcu_rst_b_o` is asserted to avoid RDC issues within the MCU warm and cold reset domains.

  - **Signal Name** `cptra_ss_mcu_clk_cg_o`
  - **Required Frequency** Same as `cptra_ss_clk_i`.
  - **Clock Source** Caliptra SS MCI clock gater
  - **Integration Notes**
     1. Gated a few clock cycles before `cptra_ss_mcu_rst_b_o` asserted and remains gated until reset is deasserted.
     2. Clock gating controlled by `cptra_ss_mcu_fw_update_rdc_clk_dis_o` and `cptra_ss_warm_reset_rdc_clk_dis_o`.
     3. Any SOC logic on a deeper reset domain than MCU can use this clock to resolve RDC issues.

### Reset

The `cptra_ss_rst_b_i` signal is the primary reset input for the Caliptra Subsystem. It must be asserted low to reset the subsystem and de-asserted high to release it from reset. Ensure that the reset is held low for a sufficient duration (minimum of 32 clock cycles) to allow the reset assertion to propagate through all internal synchronization and pipeline stages across the subsystem hierarchy.

   - **Signal Name** `cptra_ss_rst_b_i`
   - **Active Level** Active-low (`0` resets the subsystem, `1` releases reset)
   - **Reset Type** Synchronous with the `cptra_ss_clk_i` signal
   - **Integration Notes**
     - The reset signal must be synchronized to the `cptra_ss_clk_i` clock to prevent metastability issues.
     - If the reset source is asynchronous, a synchronizer circuit must be used before connecting to the subsystem.
     - During SoC initialization, assert this reset signal until all subsystem clocks and required power domains are stable.
     - It is **illegal** to only toggle `cptra_ss_rst_b_i` until both Caliptra and MCU have received at least one FW update. Failure to follow this requirement could cause them to execute out of an uninitialized SRAM.
     - SOC should assert `cptra_ss_rst_b_i` after `cptra_ss_mcu_halt_status_o` is asserted to guarantee MCU is idle. This will guarantee no outstanding AXI transactions from MCU and help avoid RDC issues.

The `cptra_ss_rst_b_o` is a delayed version of `cptra_ss_rst_b_i` to ensure `cptra_ss_rdc_clk_cg_o` is gated before reset is asserted. This reset is needed for the purpose of RDC between the warm reset domain and the cold reset/memory domain.

   - **Signal Name** `cptra_ss_rst_b_o`
   - **Active Level** Active-low (`0` resets the subsystem, `1` releases reset)
   - **Reset Type** Synchronous with the `cptra_ss_rdc_clk_cg_o` signal
   - **Integration Notes**
     1. SOCs shall use this reset for any memory logic connected to MCU SRAM or MCU MBOX to avoid RDC corruption of the memories.
     2. It is recommended to be used for SOC AXI interconnect if it is on the same reset domain as Caliptra SS to avoid RDC issues.
     3. SOC logic on `cptra_ss_rst_b_i` domain and transitions into a deeper reset domain can use this reset paired with `cptra_ss_rdc_clk_cg_o` to avoid RDC issues.

### Power Good Signal

The `cptra_ss_pwrgood_i` signal serves as an indicator of stable power for the Caliptra Subsystem. When asserted (`1`), it confirms that power is stable and the subsystem can operate normally. When deasserted (`0`), the signal triggers a **hard reset** of the subsystem. Deassertion must be synchronized to `cptra_ss_clk_i` to avoid metastability issues.

  - **Signal Name** `cptra_ss_pwrgood_i`
  - **Active Level** Active-high (`1` indicates stable power, `0` triggers reset)
  - **Assertion Type** Asynchronous
  - **Deassertion Type** Synchronous to `cptra_ss_clk_i`
  - **Integration Notes**
    1. Ensure `cptra_ss_pwrgood_i` is properly generated by the power management unit or system power controller.
    2. Since assertion is asynchronous, it must be immediately driven high once power is stable.
    3. Use a synchronizer to properly align deassertion with `cptra_ss_clk_i` to prevent glitches.
    4. If `cptra_ss_pwrgood_i` remains low, the Caliptra Subsystem will remain in a hard reset state.

### Connecting AXI Interconnect

Integrator must connect following list of manager and subordinates to axi interconnect.

- List of AXI Manager connections to AXI interconnect.

  | Manager AXI If Name           | Description                                                       |
  |-------------------------------|-------------------------------------------------------------------|
  | `cptra_ss_mcu_lsu_m_axi_if`   | Manager interface for MCU Load/Store Unit (LSU).                  |
  | `cptra_ss_mcu_ifu_m_axi_if`   | Manager interface for MCU Instruction Fetch Unit (IFU).           |
  | `cptra_ss_mcu_sb_m_axi_if`    | Manager interface for MCU System Bus (SB). Used for debug only.   |
  | `cptra_ss_cptra_core_m_axi_if`| Manager interface for the Caliptra Core AXI transactions.         |

- The following signals are unused for all AXI subordinate interfaces within Caliptra Subsystem. The AXI specification defines these signals as optional for a compliant AXI subordinate. They may be used by integrators to fine tune AXI interconnect behavior or performance. MCU AXI manager interfaces drive these signals, as documented in the VeeR EL2 specification. 
  - AxCACHE
  - AxPROT
  - AxREGION
  - AxQOS

- AXI USER width is 32-bits for all AXI interfaces in the Caliptra Subsystem. Only the Address User signals are used (ARUSER and AWUSER) for secure access filtering. Other USER signals are either tied to 0 or not used (WUSER, RUSER, BUSER). ARUSER and AWUSER must be passed unmodified through the AXI interconnect to all AXI subordinates in the Subsystem. Each logical block enforces its own AXI USER access restrictions. The AXI interconnect must additionally block untrusted AXI managers from reaching Caliptra Subsystem subordinates.

- AXI ID width at each MCU manager interface must not be modified from the configured values. ID width for each of the MCU AXI Manager interfaces is defined by the <IF_NAME>_BUS_TAG parameter from this file: [css_mcu0_el2_param.vh](../src/riscv_core/veer_el2/rtl/defines/css_mcu0_el2_param.vh). Port connections may be seen in [mcu_top.sv](../src/mcu/rtl/mcu_top.sv). ID Width of the Caliptra DMA AXI Manager interface is defined in [soc_ifc_pkg.sv](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/soc_ifc/rtl/soc_ifc_pkg.sv).
  * IFU_BUS_TAG: 3. Interconnect should support ID values 0-7.
  * LSU_BUS_TAG: 3. Interconnect should support ID values 0-7.
  * SB_BUS_TAG: 1. Interconnect should support ID values 0,1.
  * CPTRA_AXI_DMA_ID_WIDTH: 5. ID signals are tied to constant 0.

- For each AXI subordinate interface in the Subsystem the following table shows ID WIDTH default value, file to review for the configured definition, and any support for configurability.
  | Interface | Default ID WIDTH | Reference File                   | Description |
  |-----------|------------------|----------------------------------|----------------------------------------------------------------|
  | cptra_ss_cptra_core_s_axi_if | 8 | [config_defines.svh](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/integration/rtl/config_defines.svh) | Default value of 8 is controlled using the macro `CALIPTRA_AXI_ID_WIDTH`. |
  | cptra_ss_mcu_rom_s_axi_if | 8 | [config_defines.svh](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/integration/rtl/config_defines.svh) | Default value of 8 is controlled using the macro `CALIPTRA_AXI_ID_WIDTH`. |
  | cptra_ss_mci_s_axi_if | 8 | [caliptra_ss_top.sv](../src/integration/rtl/caliptra_ss_top.sv) | ID_WIDTH value is derived from the width of AxID signals in the connected AXI interface. |
  | cptra_ss_i3c_s_axi_if | 8 | [caliptra_ss_top.sv](../src/integration/rtl/caliptra_ss_top.sv) | ID_WIDTH value is derived from the width of AxID signals in the connected AXI interface. |
  | cptra_ss_lc_axi_wr, cptra_ss_lc_axi_rd | 8 | src/tlul/rtl/tlul_pkg.sv | Default value is derived from the macro `CALIPTRA_AXI_ID_WIDTH`, overrideable using the macro `CALIPTRA_SS_TLUL_AXI_ID_WIDTH`. |
  | cptra_ss_otp_core_axi_wr, cptra_ss_otp_core_axi_rd | 8 | src/tlul/rtl/tlul_pkg.sv | Default value is derived from the macro `CALIPTRA_AXI_ID_WIDTH`, overrideable using the macro `CALIPTRA_SS_TLUL_AXI_ID_WIDTH`. |

- AXI subordinates in the Subsystem may accept up to 2 Read and 2 Write requests in total, but each request is serviced in order and responses are provided in order. Integrators may configure the interconnect to issue 1 or 2 outstanding transactions, but are recommended to configure only a single outstanding request at a time for area (buffer) optimizations in the interconnect and because there is no significant performance improvement by queueing multiple requests.

- Subordinate Address Map requirements
  - The MCU is configured with several internal address assignments that must not be used when assigning SOC addresses for AXI subordinates on the AXI interconnect. The following table shows these restricted regions:

    | Start Address    | End Address      | Name        | Description                |
    |------------------|------------------|-------------------|---------------------------|
    | 64'h5000_0000    | 64'h5FFF_FFFF    | MCU DCCM             | MCU Data Closely Coupled Memory. No external subordinates may be assigned address space in the same 256MiB region as the DCCM. For more details, refer to the VeeR EL2 Programmer's Reference Manual.   |
    | 64'h6000_0000    | 64'h6FFF_FFFF    | MCU PIC              | MCU Programmable Interrupt Controller. No external subordinates may be assigned address space in the same 256MiB region as the PIC. For more details, refer to the VeeR EL2 Programmer's Reference Manual.    |

  - Integrators are permitted to define a new configuration for the MCU (as described in [MCU Core Configuration Customization](#MCU-Core-Configuration-Customization)), which may include reassigning these restricted regions to new addresses. In this case, the new address regions must adhere to this same requirement on avoiding conflicts.

- Subordinate Address Map (reference only) / List of sub connected to Interconnect

  - The following address map is a **suggested address** map for subordinates for the subsystem design. It details the memory layout and the connections between different components within the Caliptra subsystem.

    | Start Address    | End Address      | Address Width | Subordinate | Name              | Description               |
    |------------------|------------------|---------------|-------------|-------------------|---------------------------|
    | 64'h1000_0000    | 64'h1FFF_FFFF    | -             | 0           | n/a               | Reserved    |
    | 64'h2000_0000    | 64'h2000_1FFF    | 13            | 7           | USB Combo         | USB DEV0 CSRs, OCP Recovery, and Hub; see [Combo AXI memory map](CaliptraSSHardwareSpecification.md#combo-axi-memory-map) |
    | 64'h2000_2000    | 64'h2000_203F    | 6             | 9           | USB DEV1 CSR      | USB Device 1 CSRs         |
    | 64'h2000_4000    | 64'h2000_4FFF    | 12            | 1           | I3c               | I3C Core                  |
    | 64'h2100_0000    | 64'h21DF_FFFF    | 24            | 4           | MCI               | Manufacturer Control Interface (for MCU) |
    | 64'h3000_0000    | 64'h3000_FFFF    | 16            | 8           | USB DEV0 Mem      | USB Device 0 packet RAM (64 KiB) |
    | 64'h3001_0000    | 64'h3001_FFFF    | 16            | 10          | USB DEV1 Mem      | USB Device 1 packet RAM (64 KiB) |
    | 64'h8000_0000    | 64'h80FF_FFFF    | 24            | 2           | MCU ROM           | MCU ROM                  |
    | 64'hA002_0000    | 64'hA003_FFFF    | 17            | 3           | SoC IFC           | Caliptra Core AXI subordinate interface |
    | 64'h7000_0000    | 64'h7000_01FF    | 9             | 5           | Fuse Ctrl         | Fuse Controller           |
    | 64'h7000_0400    | 64'h7000_05FF    | 9             | 6           | Life Cycle Ctrl   | Life Cycle Controller     |

  - The Fuse Controller supports only its 512-byte range (offsets `0x000`–`0x1FF`) and returns SLVERR for unimplemented offsets within it. Accesses beyond offset `0x1FF` are not supported and may alias or not complete; if the interconnect allocates a larger window to the Fuse Controller, it must return an error for those addresses.

- Following are the header files path for the above suggested address map. These files would be useful in defining the address map using the given RDL Files.

  - [soc_address_map.h](../src/integration/rtl/soc_address_map/soc_address_map.h)
  - [soc_address_map_defines.svh](../src/integration/rtl/soc_address_map/soc_address_map_defines.svh)

For USB-specific base alignment, transfer restrictions, and filtering, see [USB Integration Requirements](#usb-integration-requirements).

#### Recovery Interface Base Address Straps

Integrators must allocate non-overlapping SoC AXI address windows for the I3C CSR and USB Combo interfaces and configure the interconnect to decode those windows. The [reference SoC address map](../src/integration/rtl/soc_address_map.rdl) provides example peripheral placements, not fixed SoC addresses.

For each interface, add the recovery block's peripheral-relative offset to the SoC-assigned peripheral base address and drive the resulting absolute address on the corresponding subsystem strap:

| Subsystem strap input | Address to drive | Address-map reference |
|-----------------------|------------------|-----------------------|
| `cptra_ss_strap_usb_recovery_ifc_base_addr_i` | USB Combo base + offset of the `recovery` instance in `usb_combo` | [Combo AXI memory map](CaliptraSSHardwareSpecification.md#combo-axi-memory-map), including links to the authoritative RDL and generated register map |
| `cptra_ss_strap_i3c_recovery_ifc_base_addr_i` | For the internal I3C block: I3C base + offset of `I3C_EC` in `I3CCSR` + offset of `SecFwRecoveryIf` within `I3C_EC` | [I3C recovery hardware registers](CaliptraSSHardwareSpecification.md#hardware-registers), including links to the RDL that allocates both levels of the recovery register map |

**Drive the recovery register block base, not the address of `PROT_CAP_0`.** The block base includes any leading header or reserved location; firmware adds the individual register offsets. In particular, the I3C recovery block begins with `EXTCAP_HEADER`, before `PROT_CAP_0`. Use the offsets in the linked RDL or generated register documentation rather than copying example absolute addresses.

These strap recovery addresses feed into the streaming boot select multiplexer. MCI `HW_CAPABILITIES.STREAMING_BOOT_SELECT` selects the recovery address and handshake signals forwarded to Caliptra. USB is selected by default after MCI reset.

When using I3C streaming boot, MCU firmware (or the trusted SOC configuration agent in [MCU No ROM Config](#mcu-no-rom-config)) must select I3C before Caliptra is released from reset so that Caliptra captures the I3C address when it latches its subsystem straps. For USB streaming boot, retain or select USB. Apply the [Strap Timing Requirements](#strap-timing-requirements) to both inputs.

For AXI streaming boot, also select I3C, not the unimplemented AXI selector option. Integrators must provide their own muxing/routing outside Caliptra Subsystem to connect the external AXI recovery block's handshake signals to the I3C recovery inputs and present that block's recovery register base on `cptra_ss_strap_i3c_recovery_ifc_base_addr_i`. Follow the [I3C core configuration guidance](#i3c-core) and existing [external-block instantiation and connection requirements](#soc-integration-requirements) (`CSS_I3C_1`, `CSS_I3C_2`, and `CSS_I3C_5`).

#### USB and I3C AXI Access Control

Production parts must enforce an irrevocable access policy for USB and I3C. Integrators must enable the supplied AXI USER filters unless the SoC AXI interconnect mapping/connectivity removes all access paths from unauthorized accessors to those interfaces. This applies to all USB and I3C AXI interfaces.

The USB Combo and DEV0 memory AXI interfaces must be isolated from the general SoC fabric. Only MCU LSU and Caliptra DMA may have an access path to them.

Authorized accessors are defined in [USB AXI USER Filtering](#axi-user-filtering) and [I3C AXI USER Filtering](#i3c-axi-user-filtering).

### Caliptra Subsystem Reference Register Map

[Caliptra Subsystem Reference Register Map](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=). **Please note, any addresses are for the example purpose only**.

### FW Execution Control Connections

FW Execute Control is typically controlled by Caliptra. This means `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_o` should be looped back and directly connected to `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i`. If the SOC decided to not use Caliptra Core, the SOC must drive `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i` the same way Caliptra Core drives this signal.

1. On same reset at MCI
2. Synchronous to MCI clock domain
3. 1 indicates FW patch is valid in the MCU SRAM
4. 0 indicates FW patch is invalid and will request MCU to reset itself
See Hitless Update Flow to understand exactly when this signal shall be set/cleared in the hitless FW flow.

### Caliptra Core Reset Control

Typically Caliptra reset is directly controlled by MCI. This means `cptra_ss_mci_cptra_rst_b_o` is directly looped back to `cptra_ss_mci_cptra_rst_b_i`.

If an SOC wants to keep Caliptra in reset they can tie off `cptra_ss_mci_cptra_rst_b_i` and not use `cptra_ss_mci_cptra_rst_b_o`.

If an SOC wants to modify Caliptra reset they can do so by adding additional logic to the above signals.

**NOTE**: Caliptra SS RDC and CDC are only evaluated when the MCI control is looped back to Caliptra. Any modification to this reset control requires a full RDC and CDC analysis done by the SOC integration team.

### Boot FSM Error Reset Behavior

The boot FSM's [glitch protection](CaliptraSSHardwareSpecification.md#css-bootfsm-glitch-protection) treats an invalid state encoding as a fatal error. In normal operation (`scan_mode == 0`):

1. The FSM enters BOOT\_ERROR and asserts `cptra_ss_mcu_rst_b_o` and `cptra_ss_mci_cptra_rst_b_o` low, holding MCU and Caliptra in reset without the MCU halt handshake.
2. `cptra_ss_rst_b_o` is deasserted, keeping MCI registers accessible to the SOC.
3. HW\_ERROR\_FATAL.fsm\_error is set and `cptra_ss_all_error_fatal_o` is asserted. The error cannot be masked.

**SOC recovery**

1. Apply warm reset through `cptra_ss_rst_b_i`, or cycle `cptra_ss_pwrgood_i`, to return the FSM to idle and clear the fatal output. 
2. After warm reset, clear HW\_ERROR\_FATAL.fsm\_error with a W1C write. Power-good reset clears this status bit automatically.

Clearing the status register alone does not recover the FSM or clear the fatal output, and the bit can be set again while BOOT\_ERROR remains active. 

### MCU Reset Control

Typically MCU reset is directly controlled by MCI. This means `cptra_ss_mcu_rst_b_o` is directly looped back to  `cptra_ss_mcu_rst_b_i`.

The SOC can choose to delay the MCU reset deassertion. The SOC should be aware that MCU clock enable is based off `cptra_ss_mcu_rst_b_o`.

If the SOC wants to delay assertion of MCU reset this can be done, but integrators need to be aware the MCU reset counter (`MIN_MCU_RST_COUNTER_WIDTH`) starts counting when `cptra_ss_mcu_rst_b_i` asserts. Meaning MCU could be in reset for shorter than expected. To resolve this issue the SOC should implement their own reset counter to delay the reset deassertion.

Arbitrary reset assertions/deassertions should not be done unless the integrator understands exactly what they are doing. This can cause RDC issues within Caliptra SS.

**NOTE**: Caliptra SS RDC and CDC are only evaluated when MCU reset is looped back. Any modification to this reset control requires a full RDC and CDC analysis done by the SOC integration team.

## SRAM implementation

### Overview

SRAMs are instantiated at the SoC level. Caliptra Subsystem provides the interface to export SRAMs from internal components. Components that export SRAMs include:
 - Caliptra Core (see [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md))
 - Adams Bridge (see [Adams Bridge Documentation](https://github.com/chipsalliance/adams-bridge/tree/main/docs))
 - MCU (RISC-V core)
 - MCI (Mailbox SRAM and MCU SRAM)

SRAM repair logic (for example, BIST) and its associated fuses, which is proprietary to companies and their methodologies, is implemented external to the Caliptra Subsystem boundary.

SRAMs must NOT go through BIST or repair flows across a “warm reset”. SoC shall perform SRAM repair during a powergood cycling event ("cold reset") and only prior to deasserting `cptra_ss_rst_b_i`. During powergood cycling events, SoC shall also initialize all entries in the SRAM to a 0 value prior to deasserting `cptra_ss_rst_b_i`. This requirement can not be completed by MCU (or any other components in Subsystem) because it is a function of the proprietary SRAM management logic.

MCU mailbox and executable SRAMs are implemented with ECC protection. Data width for the mailbox is 32-bits, with 7 parity bits for a Hamming-based SECDED (single-bit error correction and double-bit error detection).

### RISC-V internal memory export

To support synthesis flexibility and ease memory integration to various fabrication processes, all SRAM blocks inside the RISC-V cores (Caliptra Core and MCU) are exported to an external location in the testbench. A single unified interface connects these memory blocks to their parent logic within the RISC-V core. Any memory implementation may be used to provide SRAM functionality in the external location in the testbench, provided the implementation adheres to the interface requirements connected to control logic inside the processor. Memories behind the interface are expected to be implemented as multiple banks of SRAM, from which the RISC-V processor selects the target using an enable vector. The I-Cache has multiple ways, each containing multiple banks of memory, and SOC SRAM implementations for I-Cache must be compatible with the exported interface.

The following memories are exported:
* Instruction Closely-Coupled Memory (ICCM) (Caliptra Core only)
* Data Closely Coupled Memory (DCCM) (Caliptra Core and MCU)
* Instruction Cache (I-Cache) (MCU only)

### SRAM timing behavior
* [Writes] SRAM input wren signal is asserted simultaneously with input data and address. Input data is stored at the input address 1 clock cycle later.
* [Reads] SRAM input clock enable signal is asserted simultaneously with input address. Output data is available 1 clock cycle later from a flip-flop register stage.

The following figure shows the SRAM interface timing.

*Figure: SRAM interface timing*

![](./images/Caliptra_SRAM_interface_timing.png)

### SRAM parameterization

Parameterization for ICCM/DCCM/I-Cache memories is derived from the configuration of the VeeR RISC-V core that has been selected for Caliptra Subsystem integration. Parameters defined in the VeeR core determine signal dimensions at the Subsystem top-level interface and drive requirements for SRAM layout. For details about interface parameterization, see the [Interfaces \& Signals](#interfaces--signals) section.

### Example SRAM machine check reliability integration

This section describes an example implementation of integrator machine check reliability.

This example is applicable to scenarios where an integrator may need control of or visibility into SRAM errors for purposes of reliability or functional safety. In such cases, integrators may introduce additional layers of error injection, detection, and correction logic surrounding SRAMs. The addition of such logic is transparent to the correct function of Caliptra Subsystem, and removes integrator dependency on Caliptra Subsystem components for error logging or injection.

Note that the example assumes that data and ECC codes are in non-deterministic bit-position in the exposed SRAM interface bus. Accordingly, redundant correction coding is shown in the integrator level logic (i.e., integrator\_ecc(caliptra\_data, caliptra\_ecc)). If the Caliptra Subsystem data and ECC are deterministically separable at the Caliptra Subsystem interface, the integrator would have discretion to store the ECC codes directly and calculate integrator ECC codes for the data alone.

*Figure: Example machine check reliability implementation*

![](./images/Caliptra_machine_reliability.png)

#### Error detection and logging

1. Caliptra Subsystem IP shall interface to ECC protected memories.
2. Caliptra Subsystem IP calculates and applies its own ECC code, which produces a total of 39-bit data written to external or INTEGRATOR instantiated SRAMs.
3. Each 39-bit bank memory internally calculates 8-bit ECC on a write and stores 47 bits of data with ECC into SRAM.
4. On read access syndrome is calculated based on 39-bit data.
5. If parity error is detected and syndrome is valid, then the error is deemed single-bit and correctable.
6. If no parity error is detected but syndrome == 0 or the syndrome is invalid, the error is deemed uncorrectable.
7. On both single and double errors, the read data is modified before being returned to Caliptra Subsystem.
8. Since single-bit errors shall be corrected through INTEGRATOR instantiated logic, Caliptra Subsystem never sees single-bit errors from SRAM.
9. Double-bit or uncorrectable errors would cause unpredictable data to be returned to Caliptra Subsystem. Since this condition shall be detected and reported to MCRIP, there is no concern or expectation that Caliptra Subsystem will operate correctly after a double error.
10. On detection, single errors are reported as transparent to MCRIP, double errors are reported as fatal.
11. Along with error severity, MCRIP logs physical location of the error.
12. After MCRIP logs an error, it has a choice to send out in-band notification to an external agent.
13. MCRIP logs can be queried by SoC software.

#### Error injection

1. MCRIP supports two error injection modes: intrusive and non-intrusive.
2. Intrusive error injection:
    1. Can force a single or double error to be injected, which would result in incorrect data to be returned on read access.
    2. The intrusive error injection mode is disabled in Production fused parts via Security State signal.
3. Non-intrusive error injection:
    1. Allows external software to write into MCRIP error log registers.
    2. The non-intrusive error injection does not interfere with the operation of memories.
    3. The non-intrusive error injection is functional in Production fused parts.

#### Caliptra Subsystem error handling flow

1. Any implementation of error and recovery flows must adhere to the error handling requirements specified in [Caliptra.md](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#error-reporting-and-handling)
2. See [MCI error handling](./CaliptraSSHardwareSpecification.md#mci-error-handling) for more details on MCI error infrastructure and error handling in Caliptra Subsystem.
3. SoC level reporting and handling of fatal & non-fatal errors is product-specific architecture, outside the scope of Caliptra Subsystem definition. For example, a CPU and a PCIe device may handle fatal and non-fatal errors differently.


## Programming interface

There are two primary programming avenues to interface with the Caliptra Subsystem:

1. **MCU Firmware**
   - **Description**: This method involves programming the Microcontroller Unit (MCU) to execute firmware.
   - **Details**: For more information on how to program the MCU and execute firmware via the MCU, please refer to the [MCU Programming Interface](#mcu-programming-interface) documentation.

2. **Caliptra Firmware**
   - **Description**: This method involves programming the Caliptra Core to execute firmware.
   - **Details**: For more information on how to program and execute Caliptra Core firmware, please refer to the [Caliptra Core References and Related Specifications](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#references-and-related-specifications).

## Sequences

**Reset Sequence**:
  - De-assert `cptra_ss_rst_b_i` after the primary clock (`clk_i`) stabilizes.

## How to test

Reference tests are available at `caliptra-ss\src\integration\test_suites`

| Test Suite Name                | Description                                                                 |
|--------------------------------|-----------------------------------------------------------------------------|
| `MCU_HELLO_WORLD`              | Runs a basic "Hello World" program on the MCU to verify basic operation.    |
| `MCU_CPTRA_BRINGUP`            | Tests the bring-up sequence of the MCU in the Caliptra Subsystem.           |
| `MCU_DCCM_ACCESS`              | Validates access to the Data Closely Coupled Memory (DCCM) by the MCU.      |
| `MCU_FUSE_CTRL_BRINGUP`        | Tests the bring-up sequence of the Fuse Controller by the MCU.              |
| `MCU_LMEM_EXE`                 | Tests execution by MCU from the MCU SRAM, contained inside the MCI component. LMEM refers to Local Memory, a generic alias for MCU SRAM. |
| `MCU_MCTP_SMOKE_TEST`          | Test verifies the I3C main target operation                                 |
| `MCU_TEST_ROM_I3C_STREAMING_BOOT` | Test verifies the I3C recovery target operation by using caliptra test ROM |
| `FUSE_PROV_WITH_LC_CTRL`       | Tests fuse provisioning in conjunction with the Lifecycle Controller.       |
| `CALIPTRA_SS_LC_CTRL_BRINGUP`  | Tests the bring-up sequence of the Lifecycle Controller.                    |
| `CALIPTRA_SS_LC_CTRL_ST_TRANS` | Validates state transitions of the Lifecycle Controller.                    |


# Caliptra Core

Follow the link for
[Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md)

# MCU (Manufacturer Control Unit)

## Overview

MCU is encapsulates VeeR EL2 core that includes an iCache, a dedicated DCCM, and AXI interfaces with separate AXI USER IDs to ROM and MCI. For more details refer to [RISCV VeeR-EL2 Overview](https://github.com/chipsalliance/Cores-VeeR-EL2/blob/main/docs/source/overview.md)

### Parameters & Defines

The VeeR EL2 core instance used for MCU has been configured with these options:
- DCCM size: 16KiB (see [MCU DCCM SRAM Sizing](#mcu-dccm-sram-sizing))
- I-Cache depth: 16KiB
- ICCM: Disabled
- External Interrupt Vectors: 255

The following files from the Caliptra Subsystem repository contain the MCU configuration. Review these files for comprehensive list of MCU capabilities.<br>
src/riscv_core/veer_el2/rtl/defines/css_mcu0_common_defines.vh<br>
src/riscv_core/veer_el2/rtl/defines/css_mcu0_el2_param.vh<br>
src/riscv_core/veer_el2/rtl/defines/css_mcu0_el2_pdef.vh<br>
src/riscv_core/veer_el2/rtl/defines/defines.h

## MCU Integration Requirements


- **Ensure Proper Memory Mapping**
  - The memory layout must match the physical memory configuration of the SoC.
  - If modifications are required, update the base addresses and section placements accordingly.
  - The address regions assigned to PIC and DCCM must not include any other AXI subordinates on the interconnect.

- **Enabling Programming interface.**
  - Please refer to section [MCU Programming Interface](#MCU-Programming-interface) for details on reference linker file for the MCU bringup.

### Caliptra Core DCLS Corruption-Detection Control

The Caliptra core is instantiated in a dual-core lockstep (DCLS) configuration whose corruption-detection comparison is gated by the core's `ss_dcls_en` input. Within the subsystem this input is driven by MCI from bit [2] of the MCI `HW_CAPABILITIES` register (the `CPTRA_CORE_DCLS_CORRUPTION_DETECTION_DISABLE` field; bits [1:0] are `STREAMING_BOOT_SELECT`):

```
ss_dcls_en = ~HW_CAPABILITIES.CPTRA_CORE_DCLS_CORRUPTION_DETECTION_DISABLE   // register bit [2]
```

**DCLS corruption detection is ENABLED by default.** `HW_CAPABILITIES` resets to 0, so `ss_dcls_en` is asserted (detection active) out of reset with no firmware action required. Bit [2] is a **break-glass DISABLE**: writing it to 1 deasserts `ss_dcls_en` and turns corruption detection off.

Integration guidance:

- **Leave DCLS enabled in normal operation.** The disable exists only as a mitigation for a late-discovered DCLS bug, or to support debug; it must not be set as part of a normal boot.
- **Gate the disable on a permanent indication.** MCU ROM shall decide whether to set the disable bit based on a permanent, attestable source such as a **fuse** (not a volatile/rewritable input and not an unconditional code path). This prevents runtime actors from disabling the feature and prevents a device from silently shipping with detection off.
- **Set during configuration, then lock.** MCU ROM should write the disable decision during early configuration and then set `CAP_LOCK` so `HW_CAPABILITIES` becomes read-only until the next warm reset, making the DCLS selection immutable for the boot.

The effective DCLS state is observable (read-only) inside the Caliptra core via `CPTRA_HW_CONFIG.DCLS_en`.

## MCU Core Configuration Customization

The MCU VeeR-EL2 core can be customized by integrators to optimize for specific SoC requirements.

**Common Use Cases:**

* **Memory Architecture**: Modify ICCM/DCCM addresses and sizes for SoC memory integration
* **Power/Area Optimization**: Remove or modify features (caching, number of interrupts)
* **Performance Tuning**: Adjust cache sizes and pipeline configurations for application workloads

**Configuration Instructions:**

Refer to the [MCU Veer-EL2 Core Configuration](../README.md#mcu-veer-el2-core-configuration) section in the project README for complete step-by-step procedures.

**Validation:**

Execute the full regression test suite documented in [How to test](#how-to-test) after any configuration changes to ensure system compatibility.

## MCU DCCM SRAM Sizing

MCU's DCCM SRAM should be sized large enough to accommodate FW's stack and heap. If it is undersized, the MCU would have to rely on the MCU SRAM (accessed via AXI) for the stack/heap which has much lower performance.

## MCU SRAM MRAC Considerations

The MCU's [Memory Region Access Control (MRAC)](https://chipsalliance.github.io/Cores-VeeR-EL2/html/main/docs_rendered/html/memory-map.html#region-access-control-register-mrac) regions are hard coded to 256MB boundaries. Each 256MB region is configured with uniform attributes - everything within a region is labeled as either "side effect" or "cachable". This affects how MCU SRAM and MCU MBOX SRAM (both located within MCI) should be integrated into the SoC memory map, as different components within MCI may require different access attributes.

### Split Memory Mapping

Integrators have two main approaches for handling MCI memory mapping:

**Option 1: Contiguous MCI Address Region** - If integrators don't care about the MRAC limitations described in the following sections, they can use a standard contiguous [MCI address map](#memory-map-address-map) where all MCI components (including MCU SRAM and MCU MBOX SRAM) reside within a single 256MB region.

**Option 2: Split Memory Mapping** - Integrators can optionally split MCU SRAM and MCU MBOX SRAMs into their own dedicated 256MB regions, separate from other MCI components. This allows firmware to enable caching or disable side effects for these specific SRAMs.

### Side Effect Considerations

When MCU SRAM and MCU MBOX SRAM remain within the main MCI address space (not split off), integrators should consider the following access limitations:

**DWORD Access Requirement**: MCI peripherals (MCI CSRs, MCU trace buffer CSRs, etc) **require** "side effect" attribute enabled. When "side effect" is enabled **dword-aligned accesses are required**. Unaligned accesses, like accessing a `uint8_t`, are not permitted and will result in a read fault error in the MCU.

If you want to avoid these DWORD alignment limitations and allow more flexible access patterns, you can choose to implement the [Split Memory Mapping](#split-memory-mapping) (Option 2) in your AXI interconnect for MCU SRAM and/or MCU MBOX SRAM. This allows the SRAMs to be placed in regions without the side effect attribute.

### iCache Considerations

When MCU SRAM remains within the main MCI address space (not split off), integrators should consider the following caching limitations:

**iCache Enablement Requirement**: To enable MCU iCache, everything within the 256MB boundary containing MCU SRAM must be cachable. Since not all regions of MCI are cachable, **MCU iCache cannot be enabled** when using a contiguous MCI address map.

If you want to enable MCU iCache functionality, you must implement the [Split Memory Mapping](#split-memory-mapping) (Option 2) in your AXI interconnect. This allows MCU SRAM to be placed in a dedicated cachable region separate from other MCI components.

## MCU Programming interface

### MCU Linker Script Integration

This linker script defines the memory layout for the **MCU** firmware. It specifies the placement of various sections, ensuring proper memory mapping and execution flow.

**Example** Linker File can be found at : [ integration/test_suite/libs/riscv_hw_if/link.ld  ](../src/integration/test_suites/libs/riscv_hw_if/link.ld)

By following this linker script configuration, the **validation** firmware can be correctly mapped and executed within the **Caliptra Subsystem**. Memory mapping for the validation firmware follows these principles:
 - Instructions are stored in ROM for initial boot (.text)
 - Read-only data is stored in ROM
 - Stack and data sections are allocated to DCCM
 - MCU SRAM is used for any combination of instructions and data to demonstrate program execution, data storage and persistence, streaming boot operations, and region protections that are enforced by MCI. Test firmware and corresponding linker scripts may be found in the repository test suites directory.

### MCU External Interrupt Connections

| External interrupt vector                | Description                                                                 |
|--------------------------------|-----------------------------------------------------------------------------|
|  1              | MCI interrupts see [MCI interrupt spec](./CaliptraSSHardwareSpecification.md#mci-interrupts) and [MCI interrupt registers](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top.mci_reg.intr_block_rf)    |
|  2              | I3C Interrupts    |
|  3              | USB DEV0 interrupt |
|  4:5            | Reserved |
| `pt.PIC_TOTAL_INT:VEER_INTR_EXT_LSB` (default `255:6`) | External interrupts via `cptra_ss_mcu_ext_int` |

# Fuse Controller

## Overview

The Fuse Controller is a core component in the secure infrastructure of the system, responsible for managing the fuses and ensuring the integrity, consistency, and secure storage of sensitive data. It provides essential interfaces for direct fuse programming. The Fuse Controller interacts closely with the Lifecycle Controller (LC), FUSE macros, MCI, and Caliptra Core.

For an in-depth understanding of the Fuse Controller's functionality, including its programming flow, refer to [Caliptra Subsystem Hardware Specification Document](CaliptraSSHardwareSpecification.md).

## Parameters & Defines

| Parameter                | Default                        | Description                                         |
|--------------------------|--------------------------      |-----------------------------------------------------|
| `AlertAsyncOn`           | 5                              | Enables asynchronous transitions on alerts.         |
| `MemInitFile`            | `""`                           | Hex file to initialize the OTP macro, including ECC.|


## Interface

| Facing     | Type       | Width   | Name                          | External Name in SoC Level        | Description                                            |
|------------|------------|-------  |-------------------------------|-----------------------------------|--------------------------------------------------------|
| External   | Input      | 1       | `clk_i`                       | `cptra_ss_clk_i`                  | Fuse Controller clock input.                          |
| External   | Input      | 1       | `rst_ni`                      | `cptra_ss_rst_b_i`                | Reset signal input, active low.                       |
| Internal   | Input      | 1       | `FIPS_ZEROIZATION_CMD_i`      |                                   | Fuse Zeroization request sampled on MCI reset deassertion.|
| External   | interface  | 1       | `core_axi_wr_req`             | `cptra_ss_otp_core_axi_wr_req_i`  | AXI write request.                         |
| External   | interface  | 1       | `core_axi_wr_rsp`             | `cptra_ss_otp_core_axi_wr_rsp_o`  | AXI write response.                          |
| External   | interface  | 1       | `core_axi_rd_req`             | `cptra_ss_otp_core_axi_rd_req_i`  | AXI read request.                          |
| External   | interface  | 1       | `core_axi_rd_rsp`             | `cptra_ss_otp_core_axi_rd_rsp_o`  | AXI read response.                           |
| Internal   | Output     | 1       | `intr_otp_operation_done_o`   |                                   | Indicates that the OTP operation has completed.                                                  |
| Internal   | Output     | 1       | `intr_otp_error_o`            |                                   | OTP error interrupt output (to be connected to MCI).                                             |
| Internal   | Output     | 5       | `alerts`                      |                                   | Alert signals for critical errors.                                                               |
| Internal   | Input      | 1       | `pwr_otp_i`                   |                                   | OTP initialization request from the power manager.                                               |
| Internal   | Output     | Struct  | `pwr_otp_o`                   |                                   | OTP response to the power manager.                                                               |
| Internal   | Input      | Struct  | `lc_otp_vendor_test_i`        |                                   | Vendor test request input from LC Controller.                                                    |
| Internal   | Output     | Struct  | `lc_otp_vendor_test_o`        |                                   | Vendor test response to LC Controller.                                                           |
| Internal   | Input      | Struct  | `lc_otp_program_i`            |                                   | Lifecycle OTP programming request from LC Controller.                                            |
| Internal   | Output     | Struct  | `lc_otp_program_o`            |                                   | Lifecycle OTP programming response to LC Controller.                                             |
| Internal   | Input      | 1       | `lc_dft_en_i`                 |                                   | DFT enable input from LC Controller.                                                             |
| Internal   | Input      | 1       | `lc_escalate_en_i`            |                                   | Escalation enable input from LC Controller.                                                      |
| Internal   | Input      | 1       | `lc_check_byp_en_i`           |                                   | Clock bypass check enable input from LC Controller.                                              |
| Internal   | Output     | Struct  | `otp_lc_data_o`               |                                   | Lifecycle broadcasted data output to LC Controller.                                              |
| Internal   | Output     | Struct  | `otp_broadcast_o`             |                                   | FUSE broadcast output to Caliptra Core. This port broadcasts UDS-seed and Field-entropy-seed.    |


## Fuse Macro Memory Map and Fuse Controller CSR Address Map

The Caliptra Subsystem fuse controller supports a flexible and extensible memory map for storing one-time programmable (OTP) data. This structure is documented in the following files:
 - [Fuse Controller Register Map](../src/fuse_ctrl/doc/otp_ctrl_registers.md) for registers.
 - [Fuse Macro Memory Map](../src/fuse_ctrl/doc/otp_ctrl_mmap.md) for fuse partition map.

The current fuse memory map consists of **three main architectural segments**: **Caliptra-Core** (prefix: `CALIPTRA_CORE`), **Caliptra-Subsystem** (prefix: `CALIPTRA_SS`), **SoC/Vendor-Specific**.

This structure enables separation of responsibilities and flexibility in SoC integration. While the **Caliptra-Core fuse items** are mandatory and must adhere to the [Caliptra Fuse Map Specification](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#fuse-map), **Caliptra-Subsystem** fuses are required only when Caliptra is instantiated with Caliptra Subsystem. These Caliptra Subsystem fuses can also be configured based on SoC requirements. The **SoC/Vendor-specific** items can be customized based on integrator needs and product requirements. Therefore, the fields under SoC-specific categories can be resized or eliminated if unused.


### **SOC_SPECIFIC_IDEVID_CERTIFICATE Usage**
This field defaults to 4 bytes but can be extended to accommodate storage of a full IDevID hybrid certificate (e.g., ML-DSA + ECC) if desired. Integrators must adjust its size in the YAML config used by the generation script.


---

## FC Integration Requirements

**Connectivity, Clock & Reset, Constraints & Violations**

1. **Connectivity**:
   - The Fuse Controller must interface seamlessly with the Fuse Macros, ensuring proper ECC support during programming and read operations.
   - All AXI interfaces (`core_axi_wr_req`, `core_axi_rd_req`) must follow the protocol specifications.
   - Inputs like `lc_otp_program_i` and `pwr_otp_i` should connect properly to the Lifecycle Controller (LC) and MCI respectively.
   - Alerts must propagate correctly to the system's alert manager for error handling.

2. **Constraints & Violations**:
   - Any access to fuses must be gated by the `FUSE_CTRL_DIRECT_ACCESS_REGWEN` bit to prevent unauthorized writes.
   - There are some fuses that can be programmed only by Caliptra Core. Therefore, each AXI write should follow the access permission rule defined by `access_control_table ` in `src/fuse_ctrl/rtl/otp_ctrl_pkg.sv`.
   - Timeout conditions during consistency checks (`FUSE_CTRL_CHECK_TIMEOUT`) should trigger appropriate alerts.
   - Errors like invalid data, ECC failures, or access violations should raise alerts via the `alerts` signal.

3. **Scan Path Exclusions**:
   - **Secret partition buffers:** Secret fuse fields and their flip-flops must not be part of the scan path. The following "Buffered" partitions are sensed at power-on and held in flip-flops until the next reset:
       - `SECRET_MANUF_PARTITION`: contains the UDS seed,
       - `SECRET_PROD_PARTITION_{0,1,2,3}`: each contains field entropy, and
       - `SECRET_LC_TRANSITION_PARTITION`: contains the LC transition token digests (see [LC Integration Requirements](#lc-integration-requirements)).

     For each of these partitions, exclude the following registers, where `<Idx>` is `SecretManufPartitionIdx`, `SecretProdPartition0Idx` to `SecretProdPartition3Idx`, or `SecretLcTransitionPartitionIdx` (defined in `otp_ctrl_part_pkg.sv`, autogenerated from the OTP memory map HJSON):
       - `*::u_otp_ctrl::gen_partitions[<Idx>].gen_buffered.u_part_buf.u_otp_ctrl_ecc_reg.data_q`
       - `*::u_otp_ctrl::gen_partitions[<Idx>].gen_buffered.u_part_buf.u_otp_ctrl_ecc_reg.ecc_q`
   - **Secret broadcast (`otp_broadcast_o`):** The UDS seed and field entropy are sent to Caliptra Core through the `otp_broadcast_o` output port. Its drivers are the partition buffers above and the following output register, which must also be excluded:
       - `*::u_otp_ctrl::otp_broadcast_o`
       - Any repeater flops that backend implementation inserts on the `otp_broadcast_o` path, for example for timing or signal strength.

     Within the Caliptra Subsystem, the broadcast reaches Caliptra Core (`cptra_obf_uds_seed`, `cptra_obf_field_entropy`) through combinational logic only, so the RTL adds no other flops on this path. Caliptra Core captures these values in its `fuse_uds_seed` and `fuse_field_entropy` registers and clears them when `scan_mode` is asserted, when debug intent is asserted, or when the debug mode switches unexpectedly. If `VENDOR_SECRET_PROD_PARTITION` is generated, `otp_broadcast_o` also carries its data; its buffer registers (`<Idx>` = `VendorSecretProdPartitionIdx`) should be excluded according to the SoC's threat model for that partition.
   - **PRESENT scrambler:** The PRESENT cipher keys and digest constants are parameters in `otp_ctrl_part_pkg.sv`, autogenerated from the OTP memory map HJSON. The only register loaded from these keys is the scrambler key register. Secret partition contents also pass in the clear through the scrambler working registers while being descrambled. Exclude:
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::key_state_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::data_state_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::data_shadow_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::digest_state_q`
  - Note, the LC token partitions store only the cSHAKE128 hashes of each token, not the raw tokens themselves. The RMA token is nevertheless excluded above, because the `RMA` state enables debug and DFT and its hash must therefore not be observable. See [LC Integration Requirements](#lc-integration-requirements) for details.
  - The Fuse Controller additionally implements three hardening mechanisms that protect the secret partition hardware digests: the physical debug-intent strap (`cptra_ss_debug_intent_i`), which is sampled before Fuse Controller initialization; the `SECRET_DIGEST_READ_LOCK` Fuse Controller CSR; and the `SS_DEBUG_INTENT_MCU` MCI register. The latter two are set by the MCU after Fuse Controller initialization. Only the strap additionally prevents the secret partitions' digests from being loaded into the partition buffers; the other two cannot. All three, however, ensure that there is no software path to read the digest fields through either the named CSR or the DAI. For more details, see [Debug Intent Secret Zeroization](CaliptraSSHardwareSpecification.md#debug-intent-secret-zeroization). This is a defense-in-depth measure only: it does not remove the scan-path exclusion requirements above. Integrator must still exclude the secret buffering flops, the scrambler registers, and the `otp_broadcast_o` register from the scan chain.

---
## Direct Access Interface

Fuse macros has to be programmed via the Direct Access Interface, which comprises the following CSRs:

CSR Name                             | Description
-------------------------------------|------------------------------------
[`DIRECT_ACCESS_WDATA_0`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_wdata) | Low 32bit word to be written.
[`DIRECT_ACCESS_WDATA_1`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_wdata) | High 32bit word to be written.
[`DIRECT_ACCESS_RDATA_0`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_rdata) | Low 32bit word that has been read.
[`DIRECT_ACCESS_RDATA_1`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_rdata) | High 32bit word that has been read.
[`DIRECT_ACCESS_ADDRESS`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_address) | byte address for the access.
[`DIRECT_ACCESS_CMD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_cmd)     | Command register to trigger a read or a write access.
[`DIRECT_ACCESS_REGWEN`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_regwen)  | Write protection register for DAI.

When debug intent is asserted — or the `SECRET_DIGEST_READ_LOCK` CSR is set — a DAI read of a secret partition's hardware digest returns zero, and the corresponding named digest CSR returns only a provisioned indicator (all-ones if the sensed digest is provisioned/non-zero, otherwise zero) instead of the real digest. This applies to every secret partition that carries a hardware digest, including `SECRET_LC_TRANSITION_PARTITION`. See [Debug Intent Secret Zeroization](CaliptraSSHardwareSpecification.md#debug-intent-secret-zeroization).

## Initialization

The OTP controller initializes automatically upon power-up and is fully operational by the time the processor boots.
When debug intent is asserted via the physical strap (i.e., before this initialization), the zeroized secret partitions are not sensed and their buffer registers remain zero, while `SECRET_LC_TRANSITION_PARTITION` is sensed normally so the Life Cycle Controller can still transition; the controller still completes initialization. Debug intent asserted later through the `SS_DEBUG_INTENT_MCU` register does not change sensing (the partitions are already sensed) but still masks the digest reads. See [Debug Intent Secret Zeroization](CaliptraSSHardwareSpecification.md#debug-intent-secret-zeroization).
The only initialization steps that SW should perform are:

1. Check that the OTP controller has successfully initialized by reading [`STATUS`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#status). I.e., make sure that none of the ERROR bits are set, and that the DAI is idle ([`STATUS.DAI_IDLE`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#status)).
    - Choose whether the periodic background checks shall be subject to a timeout by programming a nonzero timeout cycle count to [`CHECK_TIMEOUT`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#check_timeout).
      In this case, the [`CHECK_TIMEOUT`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#check_timeout) register must be set before the [`INTEGRITY_CHECK_PERIOD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#integrity_check_period) and [`CONSISTENCY_CHECK_PERIOD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#consistency_check_period) registers (see next point).
    - Enable periodic background checks by programming nonzero mask values to [`INTEGRITY_CHECK_PERIOD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#integrity_check_period) and [`CONSISTENCY_CHECK_PERIOD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#consistency_check_period).
    - It is recommended to lock down the background check registers via [`CHECK_REGWEN`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#check_regwen), once the background checks have been set up

If needed, one-off integrity and consistency checks can be triggered via [`CHECK_TRIGGER`](../src/fuse_ctrl/doc/registers.md#check_trigger).
If this functionality is not needed, it is recommended to lock down the trigger register via [`CHECK_TRIGGER_REGWEN`](../src/fuse_ctrl/doc/registers.md#check_trigger_regwen).

## Programming interface
The Fuse Controller (FC) programming interface is designed to manage lifecycle states, handle fuses with ECC support, and ensure secure interactions with the fuse macros. A key component in this architecture is the Fuse Controller Filter RTL. This module intercepts and verifies the fuse programming sequence by checking that all parts of the transaction originate from the same authorized source. In doing so, the filter guarantees that fuse provisioning is performed in an atomic manner.

Atomic fuse provisioning means that only one entity can initiate the programming sequence at a time. The entire sequence—data write, address write, and command write—must complete successfully. If any phase fails or if an inconsistency is detected (for example, if the AXI user ID changes between phases), the operation is aborted, and a cold reset is required before any new programming attempt can be made.

The access control table, which defines allowed fuse address ranges along with the corresponding authorized AXI user IDs. See `access_control_table ` in `src/fuse_ctrl/rtl/otp_ctrl_pkg.sv`.

Below are the key operations supported by the programming interface:

1. **Direct Access Interface (DAI)**:
   - **Registers**:
     - `FUSE_CTRL_DIRECT_ACCESS_CMD`: Specifies the operation (`FUSE_CTRL_CMD_DAI_WRITE` for write, `FUSE_CTRL_CMD_DAI_READ` for read).
     - `FUSE_CTRL_DIRECT_ACCESS_ADDRESS`: Specifies the fuse memory address to access.
     - `FUSE_CTRL_DIRECT_ACCESS_WDATA_0`: Write data (32-bit granularity).
     - `FUSE_CTRL_DIRECT_ACCESS_WDATA_1`: Write data for 64-bit operations.
     - `FUSE_CTRL_DIRECT_ACCESS_RDATA_0`: Read data (32-bit granularity).
     - `FUSE_CTRL_DIRECT_ACCESS_RDATA_1`: Read data for 64-bit operations.
   - **Procedure**:
     - Write the address to `FUSE_CTRL_DIRECT_ACCESS_ADDRESS`.
     - For write operations:
       - Populate `FUSE_CTRL_DIRECT_ACCESS_WDATA_0` (and `FUSE_CTRL_DIRECT_ACCESS_WDATA_1` for 64-bit operations).
     - Set the command in `FUSE_CTRL_DIRECT_ACCESS_CMD`.
     - Wait for the operation to complete by polling the `DAI_IDLE` bit in `FUSE_CTRL_STATUS`.
   - **ECC Support**:
     - ECC is automatically applied during programming to ensure data integrity.

2. **Digest Calculation**:
   - Used to lock a partition after programming is complete.
   - **Registers**:
     - `FUSE_CTRL_DIRECT_ACCESS_CMD`: Use command `0x4` for digest calculation.
     - `FUSE_CTRL_DIRECT_ACCESS_ADDRESS`: Partition base address.
   - **Procedure**:
     - Write the partition base address to `FUSE_CTRL_DIRECT_ACCESS_ADDRESS`.
     - Trigger the digest calculation command (`0x4`) in `FUSE_CTRL_DIRECT_ACCESS_CMD`.
     - Poll the `DAI_IDLE` bit in `FUSE_CTRL_STATUS` to confirm the operation is complete.

## Readout Sequence

A typical readout sequence looks as follows:

  - Check whether the DAI is idle by reading the [`STATUS`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#status) register.
  - Write the byte address for the access to [`DIRECT_ACCESS_ADDRESS`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_address).
    Note that the address is aligned with the granule, meaning that either 2 or 3 LSBs of the address are ignored, depending on whether the access granule is 32 or 64bit.
  - Trigger a read command by writing 0x1 to [`DIRECT_ACCESS_CMD`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_cmd).
  - Poll the [`STATUS`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#status) until the DAI state goes back to idle.
    Alternatively, the `otp_operation_done` interrupt can be enabled up to notify the processor once an access has completed.
  - If the status register flags a DAI error, additional handling is required.
  - If the region accessed has a 32bit access granule, the 32bit chunk of read data can be read from [`DIRECT_ACCESS_RDATA_0`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_rdata).
    If the region accessed has a 64bit access granule, the 64bit chunk of read data can be read from the [`DIRECT_ACCESS_RDATA_0`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_rdata) and [`DIRECT_ACCESS_RDATA_1`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_rdata) registers.
  - Go back to the first step and repeat until all data has been read.

The hardware will set [`DIRECT_ACCESS_REGWEN`](../src/fuse_ctrl/doc/otp_ctrl_registers.md#direct_access_regwen) to 0x0 while an operation is pending in order to temporarily lock write access to the CSRs registers.

## Sequences: Reset, Boot

1. **Reset Sequence**:
   - De-assert `rst_ni` after the primary clock (`clk_i`) stabilizes.
   - Verify reset state by reading `FUSE_CTRL_STATUS`. All errors in the status register should be 0.
   - Ensure Fuse Macros are in their default state after reset.

2. **Boot Sequence**:
   - Initialize Fuse Macros by programming essential fuses using the programming interface.
   - Perform a full integrity check by triggering `FUSE_CTRL_CHECK_TRIGGER` and ensure the system is error-free before proceeding.
   - Validate readiness by checking the `FUSE_CTRL_STATUS` register.

## UDS & Field Entropy FIPS Zeroization Sequence
This sequence follows the "theory of operation" stated in this ['fuse-zeroization-programmer's-guide'](../src/fuse_ctrl/doc/fuse_ctrl_zeroization_programmers_guide.md)

Follow these steps in order to correctly zeroize the fuses and verify the operation for any partition that requires FIPS zeroization to be set (determined by zeroizable flag when a partition is generated).
1. Assert Physical Presence: Set the FIPS_zeroization_PPD pin high before taking the Caliptra subsystem out of reset. This confirms physical presence and authorizes the zeroization. When this signal is asserted, it triggers preemptive zeroization of secret FUSEs. The **MCU ROM** samples `cptra_ss_FIPS_ZEROIZATION_PPD_i` by reading the corresponding register storing its value in MCI. If `cptra_ss_FIPS_ZEROIZATION_PPD_i == HIGH`, the MCU ROM writes `32'hFFFF_FFFF` to the `ss_soc_MCU_ROM_zeroization_mask_reg` register of **MCI**. If this mask register is not set by MCU, the zeroization request is aborted by the fuse controller.
2. Issue Zeroization Commands: Trigger zeroization by sending a zeroization command to Caliptra core. Caliptra core will send a sequence of DAI (Direct Access Commands) commands to the fuse controller to perform the zeroization. The recommended order is:
   - Clear the Partition Zeroization Flag: First, send a DAI command to clear this 64-bit flag within the target partition. Executing this step first is critical, as it masks potential ECC or integrity errors if the process is interrupted by a power failure.
   - Zeroize Data Words: Send DAI zeroization commands for all data words within the partition.
   - Clear the Partition Digest: Finally, send a DAI command to clear the partition's digest.
6. Power Cycle the SOC (including Caliptra SS): Apply a cold reset to the Caliptra subsystem. FIPS_zeroization_PPD pin should now be cleared (set low).
8. Verify the Operation: From the main MCU, read the partition's digest value from the associated fuse_ctrl digest registers.
   - Success: If the register returns the expected zeroized digest value, the operation is complete.
   - Failure: If the digest does not match the zeroized value, repeat the entire sequence starting from Step 1.

## FIPS Zeroization Sequence For ECC
Zeroization is implemented within the fuse controller RTL module. It is therefore the integrator’s responsibility to ensure that the ECC bits in the corresponding fuse partition are also zeroized when a zeroization command is issued to the fuse macro. To achieve this, the integrator must provide a dedicated implementation in the fuse macro wrapper to handle zeroization of the ECC bits.

## Miscellaneous Fuse Integration Guidelines
- If there is a provisioning step where SW (non-secret) and secret partitions need to be programmed within the same reset/power cycle of a SOC, then SW partition needs to be programmed first
- Whenever a secret partition is programmed, it requires a FC reset, implying it requires a SOC reset
- ECC bits inside fuse macros MUST be zeroized per FIPS guidelines. Since these bits are implemented by SOC as a part of OTP gasket, SOC should also implement FIPS zeroization of the ECC for UDS, FE, Ratchet Seeds (OCP lock), any vendor secrets (if required by FIPS).
- FIPS zeroization of the ECC bits of a given partition must be done after the FIPS zeroization of the partition data, zeroization marker and digest.
- UDS & FE MUST ONLY be FIPS zeroized by Caliptra Core (by Subsystem default design construction doesnt allow anyone else to do this operation).
  - DAI Command Error Checking: The Caliptra core is responsible for checking the result of each DAI zeroization command to ensure it completed successfully. Any errors must be handled appropriately.
  - Partitions 0-5 should not be changed by SOC. Don’t add or remove any fields, re-adjust sizes of these partitions as Caliptra ROM may expect them to be of a fixed size.
- Fuse Macro Wrapper Requirements: The fuse_ctrl macro wrapper must implement a retry mechanism for the zeroization process. To prevent damage to the fuses, the wrapper must also avoid double writes to bits that have already been programmed. Please follow the specific integration guidelines provided by your fuse macro vendor.
- OCP Lock ratchet seeds can be FIPS zeroized by MCU
- If FIPS zeroization is required for Vendor Secret Partitions, then SOC shall generate the partition with zeroization flag, validate that the zeroization sequence documented above works as expected and uses MCU to do the FIPS zeroization. Any additional physical security protection of this partition is SOC's responsibility since the use cases are SOC defined.

## How to test : Smoke & more
The smoke test focuses on ensuring basic functionality and connectivity of the FC & LCC.


## Generating the Fuse Partitions

The configurable parts of the `fuse_ctrl`, specifically the fuse map and register interface,
are bootstrapped through a separate script `./tools/scripts/fuse_ctrl_script/gen_fuse_ctrl_partitions.py`.
For a detailed breakdown of the design rationale behind the script as well as execution instructions,
refer to [Fuse Map Generation Script](./../tools/scripts/fuse_ctrl_script/gen_fuse_ctrl_partitions.md).
# Fuse Controller Macro

The following integration section is based on the
[Generalized Open-source Interface](https://opentitan.org/earlgrey_1.0.0/book/hw/ip/otp_ctrl/doc/theory_of_operation.html#generalized-open-source-interface)
with modifications to match the Caliptra implementation.

## Overview

The Fuse Controller Macro implements a generalized open-source interface for
functional operation (described below). Any OTP redundancy mechanism like
per-word ECC is assumed to be handled inside the wrapper, which means that the
word width exposed as part of the generalized interface is the effective word
width.

## Parameters & Defines

| Parameter             | Default                    | Description                                         |
|-----------------------|----------------------------|-----------------------------------------------------|
| `Width`               | 16                         | Width of native OTP words. |
| `AddrWidth`           | `Derived`                  | Width of the address signal, derived from Depth. |
| `Depth`               | `2**OtpAddrWidth           | Depth of OTP macro.|
| `CmdWidth`            | `7`                        | Width of the OTP command. Sparsely encoded. |
| `ErrWidth`            | `3`                        | Width of error code output signal.|
| `SizeWidth`           | `2`                        | Width of the size input field. Allows to transfer up to 4 native OTP words at once. |
| `PwrSeqWidth`         | `""`                       | Hex file to initialize the OTP macro, including ECC.|
| `IfWidth`             | `2**OtpSizeWidth*OtpWidth` | Width of the wrapper data interface.|

## FC Macro Integration Requirements

The generalized open-source interface is a simple command interface with a
ready / valid handshake that makes it possible to introduce back pressure
if the OTP macro is not able to accept a command due to an ongoing operation.

In order to facilitate the scrambling and digest operations, the data width has
been sized such that data blocks up to the PRESENT block size (64bit) can be
transferred across the generalized interface. The actual size of a transfer is
determined via the size_i field. Transfer sizes are specified in multiples of
the native OTP block size, as listed below.

Value of `size_i` | #Native OTP Words | Bit Slice
------------------|-------------------|------------
2'b00             |                 1 | `{word0} = data[15:0]`
2'b01             |                 2 | `{word1, word0} = data[31:0]`
2'b10             |                 3 | `{word2, word1, word0} = data[47:0]`
2'b11             |                 4 | `{word3, word2, word1, word0} = data[63:0]`

Responses are returned in-order via an unidirectional response interface (i.e.,
without back pressure capability). Downstream logic must be able to sink the
response in any case. The response optionally carries read data, depending on
whether the operation that took place was a read or not. Also, an error signal
returns a non-zero error code in case an error occurred while carrying out the
OTP command.

The signals pertaining to the generalized open-source interface are listed below.
The signals are exposed as `cptra_ss_fuse_macro_outputs_i` and
`cptra_ss_fuse_macro_inputs_o` at the top level.

Signal                                        | Type   | Width                 | Description
----------------------------------------------|--------|-----------------------|---------------
`cptra_ss_fuse_macro_inputs_o.valid_i`        | Input  | 1                     | Valid signal for the command handshake.
`cptra_ss_fuse_macro_inputs_o.size_i`         | Input  | [`SizeWidth`-1:0]     | Number of native OTP words to transfer, minus one: `2'b00 = 1 native word` ... `2'b11 = 4 native words`.
`cptra_ss_fuse_macro_inputs_o.cmd_i`          | Input  | [`CmdWidth`-1:0]      | OTP command: `7'b1111010 = read`, `7'b1001001 = write`, `7'b1010100 = read raw`, `7'b1100111 = write raw`,  `7'b0100000 = initialize`, `7'b0111101 = zeroize`
`cptra_ss_fuse_macro_inputs_o.addr_i`         | Input  | [`$clog2(Depth)`-1:0] | OTP word address.
`cptra_ss_fuse_macro_inputs_o.wdata_i`        | Input  | [`IfWidth`-1:0]       | Write data for write commands.
`cptra_ss_fuse_macro_outputs_i.fatal_alert_o` | Output | 1                     | Fatal alert output from the FC macro. This is connected to a separate alert channel in the instantiating IP. The instantiating IP latches the alert indication and continuously outputs alert events until reset.
`cptra_ss_fuse_macro_outputs_i.ecov_alert_o`  | Output | 1                     | Recoverable alert output from the FC macro. This is connected to a separate alert channel in the instantiating IP. Should only be pulsed high for each alert occurrence. The instantiating IP then sends out a single alert event for each pulse.
`cptra_ss_fuse_macro_outputs_i.ready_o`       | Output | 1                     | Ready signal for the command handshake.
`cptra_ss_fuse_macro_outputs_i.valid_o`       | Output | 1                     | Valid signal for command response.
`cptra_ss_fuse_macro_outputs_i.rdata_o`       | Output | [`IfWidth`-1:0]       | Read data from read commands.
`cptra_ss_fuse_macro_outputs_i.err_o`         | Output | [`ErrWidth`-1:0]      | Error code.

The `write raw` and `read raw` command instructs the Fuse Controller Macro
wrapper to store / read the data in raw format without generating nor checking
integrity information. That means that the wrapper must return the raw,
uncorrected data and no integrity errors.

The `zeroize` command instructs the Fuse Macro wrapper to "erase" the addressed
value. As fuses cannot be unset, the typical erase behavior is to set all fuses
of the addressed value to `1`, ideally including the ECC bits.

The Fuse Controller Macro wrapper implements the error codes (0x0 - 0x4).

Error Code | Enum Name              | Recoverable | DAI | LCI | Unbuf | Buf   | Description
-----------|------------------------|-------------|-----|-----|-------|-------|-------------
0x0        | `NoError`              | -           |  x  |  x  |   x   |  x    | No error has occurred.
0x1        | `MacroError`           | no          |  x  |  x  |   x   |  x    | Returned if the OTP macro command did not complete successfully due to a macro malfunction.
0x2        | `MacroEccCorrError`    | yes         |  x  |  -  |   x   |  x    | A correctable ECC error has occurred during a read operation in the OTP macro.
0x3        | `MacroEccUncorrError`  | no          |  x  |  -  |   x*  |  x    | An uncorrectable ECC error has occurred during a read operation in the OTP macro. Note (*): This error is collapsed into `MacroEccCorrError` if the partition is a vendor test partition. It then becomes a recoverable error.
0x4        | `MacroWriteBlankError` | yes / no*   |  x  |  x  |   -   |  -    | This error is returned if a write operation attempted to clear an already programmed bit location. Note (*): This error is recoverable if encountered in the DAI, but unrecoverable if encountered in the LCI.

The timing diagram below illustrates the timing of a command. Note that both
read and write commands return a response, and each command is independent of
the previously issued commands. The latency from accepting a command to
returning a response depends on the underlying OTP IP and is typically larger
than 10 cycles. The returned values depend on the command type and whether an
error occurred or not.

<!--
```wavejson
{
  signal: [
    { name: 'clk_i',    wave: 'p.............' },
    { name: 'ready_o',  wave: '0..10|.10.|...' , node: '...a...c'},
    { name: 'valid_i',  wave: '01..0|1.0.|...' },
    { name: 'size_i',   wave: '03..0|3.0.|...' },
    { name: 'cmd_i',    wave: '04..0|4.0.|...' },
    { name: 'wdata_i',  wave: '05..0|5.0.|...' },
    { name: 'valid_o',  wave: '0....|..10|.10' , node: '........b...d'},
    { name: 'rdata_o',  wave: '0....|..50|.50' },
    { name: 'err_o',    wave: '0....|..40|.40' },
  ],
  edge: [
   'a~>b',
   'c~>d',
  ],
  head: {
    text: 'Timing of an OTP command.',
  },
  foot: {
    text: "Cmd's are accepted in cycles 3/7, and the corresponding responses return in cycles 8/12.",
    tick: 0,
  }
}
```
-->
![](images/OTP_commands.png)

Note that the default configuration of the Fuse Controller allows up to two
outstanding OTP commands, meaning that it is permissible to acknowledge an
incoming command and start working on it while the results of the last command
are still in the process of being output (e.g., due to an output register
stage).

The Fuse Controller Macro uses the following signals to interface with the
Fuse Controller.

### Generic Strap Port Usage for FC Register Locations

To support flexible integration across varying fuse partition generations, Caliptra ROM uses two generic strap ports to locate fuse controller registers.

#### Why These Straps Are Needed

Each fuse partition generation introduces new error bits into the status register. This causes the **idle bit** to shift leftward, changing its position within the `SOC_OTP_CTRL_STATUS` register. Similarly, the **CMD register** may shift downward in memory if new fuse partition definitions introduce additional registers like `ADDR`, `WDATA0`, `RDATA0`, etc.

Because of these dynamic shifts:
- The **idle bit location** cannot be hardcoded.
- The **CMD register address** must be explicitly provided, even though the other fuse controller registers are laid out consecutively.

#### Strap Definitions
- **`cptra_ss_strap_generic_0_i`**
  A 32-bit input strap that encodes:
  - **Upper 16 bits**: Bit index of the idle status bit (`IDLE_BIT_STATUS`) within `SOC_OTP_CTRL_STATUS`.
  - **Lower 16 bits**: Offset address of `SOC_OTP_CTRL_STATUS` within the `SOC_IFC_REG` space, relative to `SOC_OTP_CTRL_BASE_ADDR`.

  This allows the ROM to accurately monitor the fuse controller's idle state regardless of partition-induced shifts.

- **`cptra_ss_strap_generic_1_i`**
  A 32-bit input strap that provides the address of the **CMD register**.
  Since the fuse controller registers are laid out consecutively, specifying the CMD register is sufficient for the ROM to infer the locations of adjacent registers like `ADDR`, `WDATA0`, and `RDATA0`.


## FC Macro Test Interface

The Fuse Controller Macro requires a test interface to be able to access the
underlying OTP debug access interface and power manager controller. During
early manufacturing, the test interface can be used to run BIST and repair
flows before performing a non-volatile raw unlock operation.

For security reasons, it must be ensured that it is not possible to read /
program arbitrary OTP memory locations through the test interface. Only
specific, pre-defined test locations shall be readable and programmable. Access
to debug access interface must also be disabled once the device is in
mission mode (i.e. PROD life cycle state).

### `cptra_ss_otp_dft_en_o` — fuse macro wrapper DFT enable

Caliptra Subsystem exposes a dedicated single-bit output,
`cptra_ss_otp_dft_en_o`, that the integrator shall use to gate the fuse macro
wrapper's DFT / characterization interface. It is registered on
`cptra_ss_rdc_clk_cg_o` and reset by `cptra_ss_rst_b_o`, and is asserted only
when all of the following hold:

1. The life cycle state read out of OTP is valid. Note that
   `caliptra_ss_otp_state_valid_o` is combinational while the decoded state is
   registered, so the state it qualifies is only settled in the *following*
   cycle. The valid is therefore delayed by one cycle internally before it is
   combined with the state, so the output can never open on a stale state.
2. The Life Cycle Controller DFT enable (`lc_dft_en_i`) is `On`.
3. The steady-state life cycle (`caliptra_ss_life_cycle_steady_state_o`) is not
   `RMA`.

Otherwise the signal is low and fuse macro debug shall be disabled.

Note that this signal is derived directly from the Life Cycle Controller DFT
enable. Unlike `cptra_ss_soc_dft_en_o`, it is **not** additionally asserted by
the MCI debug-unlock mask registers, so a debug-unlock grant alone does not open
the fuse macro wrapper.

**Why this signal exists.** Bring-up and failure analysis of the fuse macro
wrapper require visibility into the wrapper logic itself — running BIST/repair
flows and writing characterization values over the wrapper's test interface.
Reusing `cptra_ss_soc_dft_en_o` for this purpose would be too permissive,
because that signal is also asserted in `RMA`. `cptra_ss_otp_dft_en_o` therefore
carries the same DFT grant with the additional RMA qualification, giving the
integrator a single pin to gate fuse macro debug.

**Scope and restrictions.** This signal enables debug of the **fuse macro
wrapper logic only**. It does not, and shall not be used to, provide any path
to scan or otherwise observe the contents of the secret OTP partitions. It
shall be connected only to the **non-secret** OTP wrapper DFT logic; the scan
exclusions in [FC Integration Requirements](#fc-integration-requirements)
continue to apply in full and are not relaxed by this signal.

**Access restriction.** Debug performed through this interface shall be
reachable only over the JTAG interface or by the MCU. The integrator shall
ensure that no other SoC component can drive or observe the fuse macro test
interface gated by this signal.

## Life Cycle OTP Programming Behavior and Integrator Responsibilities
During a life‑cycle transition, the Caliptra Life Cycle Controller performs two OTP write operations to the transition‑counter and life‑cycle‑state fields. This behavior is architecturally defined and required for secure, fault‑resistant state progression. Although only one field changes in each phase, both fields reside within the same OTP word, so the macro receives two programming operations that may include writing some bits to the same value they already hold. This programming pattern is expected and safe for OTP implementations that correctly support word‑level writes, including rewriting a bit with the same value (1 -> 1).

Integrators must ensure that their OTP macro or wrapper supports rewriting fields without generating errors, and that the macro’s burn semantics align with Caliptra’s assumption that “burn” corresponds to writing a logical 1. If an OTP vendor interprets 0 as a burn operation or cannot tolerate 1 -> 1 writes, the integrator must adapt their wrapper—for example, by inverting the encoding or using per‑bit write‑enable—to ensure compatibility.


# Life Cycle Controller

## Overview

The LC Controller (Lifecycle Controller) is a critical component of the Caliptra Subsystem, responsible for securely managing the lifecycle states of the chip. The LC Controller interacts with other subsystems such as the Fuse Controller, MCI, AXI interconnect, and JTAG TAP to enforce secure transitions, validate tokens, and generate error conditions. Additionally, it implements escalation mechanisms to respond to security breaches, enabling the chip to enter secure states like SCRAP.

For a detailed description of the Lifecycle Controller's architecture, design, and operational flow, refer to [Caliptra Subsystem Hardware Specification Document](CaliptraSSHardwareSpecification.md).

## Parameters & Defines

Parameter                        | Default (Max)  | Description
---------------------------------|----------------|---------------
`AlertAsyncOn`                   | 2'b11          |
`IdcodeValue`                    | `32'h00000001` | Idcode for the LC JTAG TAP.
`RndCnstLcKeymgrDivInvalid`      | (see RTL)      | Diversification value used for all invalid life cycle states.
`RndCnstLcKeymgrDivTestUnlocked` | (see RTL)      | Diversification value used for the TEST_UNLOCKED* life cycle states.
`RndCnstLcKeymgrDivDev`          | (see RTL)      | Diversification value used for the DEV life cycle state.
`RndCnstLcKeymgrDivProduction`   | (see RTL)      | Diversification value used for the PROD/PROD_END life cycle states.
`RndCnstLcKeymgrDivRma`          | (see RTL)      | Diversification value used for the RMA life cycle state.

## Interface


Facing      | Type       | width  | Name                  |  External Name in SoC Level         | Description   |
------------|:-----------|:-------|:----------------------|:------------------------------------|:-------       |
External    |input       |   1    | `clk_i`               | `cptra_ss_clk_i`                    | clock         |
External    |input       |   1    | `rst_ni`              | `cptra_ss_rst_b_i`                  | LC controller reset input, active low|
External    |input       |   1    | `lc_sec_volatile_raw_unlock_en_i`              | `cptra_ss_lc_sec_volatile_raw_unlock_en_i`                  | Enables Volatile TEST_UNLOCKED0 state transition infra|
External    |input       |   128  | `raw_unlock_token_hashed_i`    | `cptra_ss_raw_unlock_token_hashed_i`         | Hashed token for RAW unlock |
External    |input       |   1    | `Allow_RMA_or_SCRAP_on_PPD`    | `cptra_ss_lc_Allow_RMA_or_SCRAP_on_PPD_i`    | This is GPIO strap pin. This pin should be high until LC completes its state transition to RMA or SCRAP.|
External    |input       | `$bits(axi_struct_pkg::axi_wr_req_t)` | `axi_wr_req` | `cptra_ss_lc_axi_wr_req_i` | LC controller AXI write request input |
External    |output      | `$bits(axi_struct_pkg::axi_wr_rsp_t)` | `axi_wr_rsp` | `cptra_ss_lc_axi_wr_rsp_o` | LC controller AXI write response output |
External    |input       | `$bits(axi_struct_pkg::axi_rd_req_t)` | `axi_rd_req` | `cptra_ss_lc_axi_rd_req_i` | LC controller AXI read request input |
External    |output      | `$bits(axi_struct_pkg::axi_rd_rsp_t)` | `axi_rd_rsp` | `cptra_ss_lc_axi_rd_rsp_o` | LC controller AXI read response output |
External    |input       | `$bits(jtag_pkg::jtag_req_t)` | `jtag_i` | `cptra_ss_lc_ctrl_jtag_i` | LC controller JTAG request input |
External    |output      | `$bits(jtag_pkg::jtag_rsp_t)` | `jtag_o` | `cptra_ss_lc_ctrl_jtag_o` | LC controller JTAG response output |
External    |input       |   1    | `scan_rst_ni`         | `cptra_ss_lc_ctrl_scan_rst_ni_i`    | LC controller scan reset input, active low|
Internal    |output      |   3    | `alerts`              |                                     | Alert outputs generated by LCC if there is an error due to one of following: register bus, lc state and fuse programming |
External    |input       |   1    | `esc_scrap_state0`    | `cptra_ss_lc_esclate_scrap_state0_i`| An escalation input that leads LC controller to enter into SCRAP mode  |
External    |input       |   1    | `esc_scrap_state1`    | `cptra_ss_lc_esclate_scrap_state1_i`| An escalation input that leads LC controller to enter into SCRAP mode  |
Internal    |input       |   1    | `pwr_lc_i`            |                                     | A power initilization input coming from MCI |
Internal    |struct      |   1    | `pwr_lc_o`            |                                     | Two outputs show: (i) LC controller can accept a request, (ii) LC is initialized. |
Internal    |struct      |   1    | `lc_otp_vendor_test_o`|                                     | Access to fuse controller for vendor test partitions |
Internal    |struct      |   1    | `lc_otp_vendor_test_i`|                                     | Access to fuse controller for vendor test partitions |
Internal    |struct      |   1    | `lc_otp_program_o`    |                                     | Programming interface to fuse controller to update LCC state and couter |
Internal    |struct      |   1    | `lc_otp_program_i`    |                                     | Programming interface from fuse controller to update LCC state and couter |
Internal    |struct      |   1    | `otp_lc_data_i`       |                                     | Broadcasted values from the fuse controller |
Internal    |output      |   1    | `lc_dft_en_o`         |                                     | DFT enable to MCI |
Internal    |output      |   1    | `lc_hw_debug_en_o`    |                                     | CLTAP enable to MCI |
External    |output      | `$bits(lc_ctrl_pkg::lc_tx_t)` | `lc_escalate_en_o` | `cptra_ss_lc_escalate_en_o` | Broadcast signal to promote escalation in SoC |
External    |output      | `$bits(lc_ctrl_pkg::lc_tx_t)` | `lc_check_byp_en_o` | `cptra_ss_lc_check_byp_en_o` | Bypasses the fuse controller's life-cycle partition consistency checks during a life-cycle transition |
External    |output      | `$bits(lc_ctrl_pkg::lc_tx_t)` | `lc_clk_byp_req_o` | `cptra_ss_lc_clk_byp_req_o` | Request to the SoC to switch `cptra_ss_clk_i` to a stable external clock source; stays asserted until the LCC is reset |
External    |input       | `$bits(lc_ctrl_pkg::lc_tx_t)` | `lc_clk_byp_ack_i` | `cptra_ss_lc_clk_byp_ack_i` | Acknowledgment from the SoC that `cptra_ss_clk_i` has been switched to the external clock source |
Internal    |input       |   1    | `otp_device_id_i`     |                                     | Unused port              |
Internal    |input       |   1    | `otp_manuf_state_i`   |                                     | Unused port               |
Internal    |output      |   1    | `hw_rev_o`            |                                     | Unused port              |


## Fuse Macro Memory Map / Fuse Controller CSR Address Map

See [Life-cycle Controller Register Map](../src/lc_ctrl/rtl/lc_ctrl.rdl).

## LC Integration Requirements

**Connectivity, Clock & Reset, Constraints & Violations**

1. **Connectivity**:
   - Ensure proper routing of all signals to avoid conflicts with other modules.
   - Interfaces like `jtag` and `axi` must adhere to the defined protocol specifications.
   - Escalation signals (`esc_scrap_state0` and `esc_scrap_state1`) brings LC controller into temporal SCRAP mode (Escalation state) and therefore needs to be connected to a dedicated controller.
   - `Allow_RMA_or_SCRAP_on_PPD` needs to be tied 0 if it is not being used. Otherwise, it might break LC controller's internal FSM.
   - Avoid glitches on `Allow_RMA_or_SCRAP_on_PPD` and escalation inputs (`esc_scrap_state0`, `esc_scrap_state1`) that could cause unintended transitions.
   - Verify that all output signals, including alerts, remain within the expected ranges under normal operation.
2. **IMPORTANT SOC REQUIREMENT**:
    - The life cycle controller can request the SoC to switch the clock that drives `cptra_ss_clk_i` to a stable external clock source. This is typically used for fuse programming when a stable clock is not yet available within the SoC (as explained in other sections). The Caliptra Subsystem has a single clock input; both the internal and the external clock are SoC clock sources that SoC muxes onto `cptra_ss_clk_i`. The request (`cptra_ss_lc_clk_byp_req_o`) is asserted only in the RAW, TEST_* and RMA states, after `TRANSITION_CTRL.EXT_CLOCK_EN` is set over JTAG or AXI. Before programming the fuse macro, the life cycle controller waits for the acknowledgement (`cptra_ss_lc_clk_byp_ack_i`). The acknowledgement must remain equal to the request until the transition completes; otherwise, the life cycle controller aborts the transition with a program error, and SoC must go through a reset cycle and redo the above steps. The request is not deasserted until the life cycle controller is reset; there is no separate request to switch back to the internal clock. This must be verified by the SoC as a part of Caliptra subsystem integration checks.

    To protect from clock stretching attacks Caliptra mandates using a clock source that is constructed within the SOC (eg. PLL, Calibrated Ring Oscillator, etc). For such a clock source, a SOC may require fuses to be programmed. TP programming demands a reliable and deterministic clock signal to ensure correct fuse write operations; which SOC may not have during the early phases of manufacturing flow due to above constraints. In order to overcome this issue, this `external clock` can be used typically in the manufacturing phase of a SOC; and for such SOCs this external clock is supplied from a platform (e.g an ATE). Since the Caliptra subsystem includes only one clock input (`cptra_ss_clk_i`), the SoC integrator is responsible for ensuring that this input can be switched to a stable source.

    The Life-cycle Controller requires a token to execute conditional state transitions. All tokens reside within a single partition, which the integrator can lock only once. Therefore, if any required tokens are not programmed before the partition is locked, they will remain at their default value of 0 and cannot be updated afterward.

    - The life-cycle controller exposes an `LC_STATE` register that carries the life-cycle controller state, which the SoC can read to determine the current life-cycle state. In addition, the Caliptra Subsystem top level provides the `caliptra_ss_life_cycle_steady_state_o` and `caliptra_ss_otp_state_valid_o` signals, which are broadcast from the fuse controller. Whenever `caliptra_ss_otp_state_valid_o` is asserted, `caliptra_ss_life_cycle_steady_state_o` reflects the latest life-cycle state stored in the fuse macro in the following cycle. Because the fuse controller is initialized earlier than the life-cycle controller, these broadcast state signals are derived from the fuse controller. Note that `caliptra_ss_otp_state_valid_o` is driven low by the fuse controller if a fatal error occurs in the fuse controller or if an escalation signal is asserted by the life-cycle controller. In contrast, `LC_STATE` provides the life-cycle controller’s own view of the state, independent of the fuse controller’s errors such as entering SCRAP state.

    Volatile-unlock state transitions are not reflected by the fuse controller, and therefore `caliptra_ss_life_cycle_steady_state_o` and `caliptra_ss_otp_state_valid_o` do not capture state transitions granted exclusively by the life-cycle controller. To cover this case, the Caliptra Subsystem also broadcasts `caliptra_ss_volatile_raw_unlock_success_o`, which is asserted by the life-cycle controller to indicate that the volatile-unlock state has been granted.

3. **Scan Path Exclusions**:
   - **RAW\_UNLOCK token**: does **not** need to be excluded from the scan chain.
     - It is not provisioned through the fuse macro; it is driven in through the `cptra_ss_raw_unlock_token_hashed_i` top-level input and is therefore held in gates.
     - This token is accepted only in the `RAW` state, to switch from `RAW` to `TEST_UNLOCKED0`. Since the life-cycle controller is forward-only and no state can transition back to `RAW`, the token becomes unusable once the device leaves `RAW`. Caliptra Subsystem secrets are provisioned only in `MANUF` (`DEV`) or later states, because the Fuse Controller rejects UDS and Field Entropy writes while Caliptra is in debug mode, which is the case in the `TEST_UNLOCKED_x` states reachable with this token.
     - This applies to Caliptra Subsystem assets and threat model only. An SoC concerned about reverse engineering of its own IP through DFT/debug access on blank parts may still exclude the token, using the hierarchies `*::lc_ctrl_fsm::hashed_tokens_{upper, lower}[RawUnlockTokenIdx]` and `*::lc_ctrl_fsm::hashed_token_mux`.
   - **Fuse-provisioned LC transition tokens**: the fuse macro stores only their cSHAKE128 digests and never the raw tokens.
     - Since the first Caliptra Subsystem secret (UDS) is provisioned in `MANUF` (`DEV`), the tokens of interest are those used to transition from `MANUF` onwards. Of these, only the RMA token is a concern: the `MANUF -> PROD` and `-> PROD_END` transitions unlock states that do not enable debug, and transitions to `SCRAP` are unconditional.
     - The RMA token **must** be excluded from the scan chain, because the `RMA` state enables debug and DFT. Even though only its cSHAKE128 digest is stored in the fuse macro, the digest must not be observable, due to the collision risk. The digests are held in the buffered register of the `SECRET_LC_TRANSITION` partition, which covers all LC transition tokens, so the following hierarchies must be excluded:
       - `*::u_otp_ctrl::gen_partitions[SecretLcTransitionPartitionIdx].gen_buffered.u_part_buf.u_otp_ctrl_ecc_reg.data_q`
       - `*::u_otp_ctrl::gen_partitions[SecretLcTransitionPartitionIdx].gen_buffered.u_part_buf.u_otp_ctrl_ecc_reg.ecc_q`

       The `SECRET_LC_TRANSITION` partition is also scrambled, so its contents pass through the shared scrambler datapath in the clear while the partition is descrambled during initialization. The scrambler working registers must therefore be excluded as well:
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::data_state_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::data_shadow_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::digest_state_q`
       - `*::u_otp_ctrl::u_otp_ctrl_scrmbl::key_state_q`

4. **RAW Unlock Token**:
   - The `cptra_ss_raw_unlock_token_hashed_i` top-level input defines the *hashed* value of the
     RAW unlock token. The hashed value is generated from the *unhashed* RAW unlock token, which
     the integrator must obtain from a cryptographically secure random number generator. Both the
     hashed and the unhashed token must be kept secret. To generate the hashed token (and
     optionally also the unhashed token), `tools/scripts/lc_ctrl_script/gen_lc_ctrl_token.py` can
     be used.
   - The *unhashed* RAW unlock token is required in SW that performs a *non-volatile* RAW unlock.
   - The *hashed* RAW unlock token is stored in HW (see first bullet point) and required in SW
     that performs a *volatile* RAW unlock.

## Programming Interface

The LC Controller's programming interface facilitates lifecycle state transitions, secure token authentication, and system initialization. Below are the key programming steps:

1. **Initialization**:
   - Ensure the LC Controller is ready by polling the `LC_CTRL_STATUS_OFFSET` register for the `READY_MASK` bit.
   - Verify initialization is complete using the `INIT_MASK` bit in the same register.
   - Corresponding fuse partitions need to be provisioned in order to perform state transitions

2. **Lifecycle State Transitions**:
   - Claim the transition mutex by writing `0x96` (MuBi8True) to `LC_CTRL_CLAIM_TRANSITION_IF_OFFSET` and polling until the value is correctly latched.
   - Set the desired next lifecycle state by writing to `LC_CTRL_TRANSITION_TARGET_OFFSET`.
   - Write the 128-bit transition token (if required) into the `LC_CTRL_TRANSITION_TOKEN_*_OFFSET` registers.
   - Trigger the state transition by writing `0x1` to `LC_CTRL_TRANSITION_CMD_OFFSET`.
   - Poll the `LC_CTRL_STATUS_OFFSET` register to monitor for successful state transition or detect errors such as token errors, OTP errors, or RMA strap violations.
   - Each TEST_UNLOCKED state has its own TOKEN (see See [Fuse Memory Map](../src/fuse_ctrl/doc/otp_ctrl_mmap.md)).
   - During a state transition, an asserted reset or zeroization command can cause permanent life-cycle state corruption.

3. **Token Validation**:
   - For conditional state transitions, provide the transition token before the transition request.
   - Token format and fuse provisioning are illustrated with a python implementation:
```python
from Crypto.Hash import cSHAKE128

# Raw (unhashed) token as a 128-bit integer
value = 0x318372c87790628a05f493b472f04808
data = value.to_bytes(16, byteorder='little')
# data (byte-array) = [0x08, 0x48, 0xf0, 0x72, 0xb4, 0x93, 0xf4, 0x05,
#                      0x8a, 0x62, 0x90, 0x77, 0xc8, 0x72, 0x83, 0x31]

custom = 'LC_CTRL'.encode('UTF-8')
shake = cSHAKE128.new(data=data, custom=custom)
hashed_token = shake.read(16)
# hashed_token (byte-array) = [0xad, 0x5a, 0x3d, 0x23, 0xa0, 0xd8, 0xe7, 0x26,
#                               0xd5, 0x74, 0x84, 0xa6, 0x68, 0xa0, 0x9c, 0x4c]
# hashed_token as big-endian hex = 0x4c9ca068a68474d526e7d8a0233d5aad
#
# HKMS must provision this hashed_token byte-array into the corresponding
# fuse location in SECRET_LC_TRANSITION_PARTITION via the DAI.

# To unlock a state having the shake condition above, the LCC needs
# to get the following raw token input set:
TOKEN_write(LC_CTRL_TRANSITION_TOKEN_0_OFFSET, 0x72f04808)
TOKEN_write(LC_CTRL_TRANSITION_TOKEN_1_OFFSET, 0x7790628a)
TOKEN_write(LC_CTRL_TRANSITION_TOKEN_2_OFFSET, 0x05f493b4)
TOKEN_write(LC_CTRL_TRANSITION_TOKEN_3_OFFSET, 0x318372c8)

```

4. **RMA and SCRAP Strap Handling**:
   - Ensure the `Allow_RMA_or_SCRAP_on_PPD` GPIO strap is asserted for RMA or SCRAP transitions. Transitions without this strap will fail with an appropriate status in the `LC_CTRL_STATUS_OFFSET` register.

## Sequences: Reset, Boot

1. **Reset Sequence**:
   - Bring the LC Controller out of reset by asserting and de-asserting `rst_ni` after clock stabilization.
   - Perform a reset sequence after each state transition routine

2. **Boot Sequence**:
   - Enable MCI that initialize the LC controller.
   - Verify successful initialization by reading `LC_CTRL_STATUS_OFFSET`.

4. **Error Scenarios**:
   - Test scenarios where invalid tokens, Fuse errors, or missing RMA straps are injected to validate error handling and system recovery mechanisms.

5. **MCI Masking Registers for LCC Decoding Signals**:
   - The MCI provides a set of masking registers that allow the SoC integrator to explicitly masks Caliptra Core–debug level, SOC_DFT_EN and SOC_HW_DEBUG_EN. Caliptra Core expresses its debug grant through the `ss_soc_dbg_unlock_level_i` vector, where each bit represents a distinct debug unlock level. These requests are not acted upon directly; instead, they are first AND-masked with SoC-programmed MCI registers to ensure that only integrator-approved debug levels can be enabled.
   - For production debug unlock, the integrator must program `MCI_REG_SOC_PROD_DEBUG_STATE_0` and `MCI_REG_SOC_PROD_DEBUG_STATE_1` MCI registers. Together, these registers form a 64-bit mask that gates `ss_soc_dbg_unlock_level_i`. A debug level is considered enabled only if the corresponding bit is set both in Caliptra Core’s unlock request vector and in the SoC-programmed mask. For example, if Caliptra Core asserts the fifth debug level by setting `ss_soc_dbg_unlock_level_i[4]`, the integrator must also set bit of `MCI_REG_SOC_PROD_DEBUG_STATE[1:0][4]` for that level to take effect.
   - The same masking mechanism applies to SOC_DFT_EN enable and SOC_HW_DEBUG_EN. For these, MCI offers `MCI_REG_SOC_DFT_EN_0`, `MCI_REG_SOC_DFT_EN_1` and `MCI_REG_SOC_HW_DEBUG_EN_0`, `MCI_REG_SOC_HW_DEBUG_EN_1` mask registers. These are also masked with `ss_soc_dbg_unlock_level_i`. If this masking (AND operation) results in a value that has `1` in it. The corresponding enable signal is set to high.

## How to Test: Smoke & More

### Smoke Test
1. **Basic Connectivity**:
   - Verify the LC Controller responds to read and write operations on key registers (e.g., `LC_CTRL_STATUS_OFFSET`, `LC_CTRL_CLAIM_TRANSITION_IF_OFFSET`).

2. **Basic Initialization**:
   - Check that the `READY_MASK` and `INIT_MASK` bits in `LC_CTRL_STATUS_OFFSET` transition to the expected values during initialization.

3. **Lifecycle Transition**:
   - Perform a single state transition (e.g., `RAW` to `TEST_UNLOCKED0`)

### Functional Tests
1. **Full Lifecycle Sequence**:
   - Run all lifecycle transition functions and validate each transition step via the status register and debug messages.

2. **Error Injection**:
   - Test token errors by providing invalid tokens during a transition request.
   - Simulate OTP errors by corrupting OTP data or configuration.
   - Test RMA transitions with and without the `Allow_RMA_or_SCRAP_on_PPD` GPIO strap.
   - Test SCRAP transitions with and without the `Allow_RMA_or_SCRAP_on_PPD` GPIO strap.

3. **Boundary Testing**:
   - Verify correct operation under boundary conditions, such as repeated transitions, simultaneous requests, or rapid reset sequences.

### Advanced Tests
1. **Stress Test**:
   - Perform rapid transitions through multiple lifecycle states to validate system robustness.
   - Simulate power interruptions during critical operations.

2. **Integration Tests**:
   - Verify interaction with other modules such as the fuse controller and MCI during state transitions.



# MCI

## Overview
Manufacturer Control Interface provides the following features for Caliptra SS:

* Boot Sequencer for the SS

    * FC Init

    * LCC Init

    * MCU Reset

        * Hitless Update Capability

* Caliptra Reset

* MCU SRAM

* MCU Trace Buffer

* MCU watchdog timer

* Mailboxes

* LCC State Translator for Caliptra Core

* Error Aggregation

* Register Bank for MCU/SOC

The Boot Sequence is what brings the subsystem up. It will do fuse controller and life cycle controller initialization. It then brings up MCU and Caliptra based on the breakpoint and no rom config input pins. Once MCI has done the subsystem bring up, it provides other functionality like the MCU SRAM, DAM for MCU, Error aggregation for the SS and more.

If there is an issue within MCI whether it be the Boot Sequencer or another component. The SOC can utilize the breakpoint and DMI capability to halt the Boot Sequencer before bring up the MCU and do targeted register accesses via the DMI port which is connected to the MCU.

*MCI Block Diagram*:

![](images/MCI-Integ-Block-Diagram.png)


## Parameters & Defines

*Note: Additional parameter limitations can be seen in the Requirements section*

**Table: AXI Integration Parameters**

| Facing | Parameter name | Location | Description |
| :---- | :---- | :---- | :---- |
| External | `AXI_ADDR_WIDTH` | mci\_top | AXI address width |
| External | `AXI_DATA_WIDTH` | mci\_top | AXI data width |
| External | `AXI_USER_WIDTH` | mci\_top | AXI user width |
| External | `AXI_ID_WIDTH` | mci\_top | AXI ID width |

**Table: MCU SRAM Integration Parameters**

| Facing | Parameter name | Location | Description |
| :---- | :---- | :---- | :---- |
| External | `MCU_SRAM_SIZE_KB`  | mci\_top | Size of MCU SRAM in KB. i.e. Min: 4 Max: 2048(2MB) |

**Table: MCI Boot Sequencer Integration Parameters**

| Facing | Parameter name | Location | Description |
| :---- | :---- | :---- | :---- |
| External | `MIN_MCU_RST_COUNTER_WIDTH` | mci\_top | Size of MCU reset counter which determines the min reset time for the MCU. When the timer overflows MCU can be brought up. |

**Table: MCI MBOX Integration Parameters**

| Facing   | Parameter name              | Location | Description                                                                 |
|:-------- |:----------------------------|:---------|:-------------------------------------------------------------------------- |
| External    | `MCU_SET_MBOX0_AXI_USER_INTEG`   | mci_top  | Determines if VALID_AXI_USER will be used by MCI                                                                   |
| External    | `MCU_MBOX0_VALID_AXI_USER`   | mci_top  | MBOX0 AXI user list enabled by SET_MBOX0_AXI_USER_INTEG                                                                   |
| External | `MCU_MBOX0_SIZE_KB`         | mci_top | Size of MBOX0 SRAM. If set to 0 the entire MBOX0 is removed from MCI. Min: 0 Max: 2048 (2MB) |
| External    | `MCU_SET_MBOX1_AXI_USER_INTEG`   | mci_top  | Determines if VALID_AXI_USER will be used by MCI                                                                   |
| External    | `MCU_MBOX1_VALID_AXI_USER`   | mci_top  | MBOX1 AXI user list enabled by SET_MBOX0_AXI_USER_INTEG                                                                   |
| External | `MCU_MBOX1_SIZE_KB`         | external | Size of MBOX1 SRAM. If set to 0 the entire MBOX1 is removed from MCI. Min: 0 Max: 2048 (2MB) |
| External | `MCU_ROM_PATCH_SRAM_SIZE_KB` | external | Size of the MCU ROM patch SRAM. If set to 0 the patch SRAM is removed from MCI. Min: 0 Max: 2048 (2MB). Default: 4 |

**Table: MCI Integration Definitions**

| Defines | Defines file | Description |
| :---- | :---- | :---- |
| NONE DEFINED |  |  |

## Interface

*Note: Additional interface connection requirements/guidance can be seen in the Requirements section*

*Note: Any port listed as “STATIC” must be stable before mci\_pwrgood is asserted. If the signal changes value after mci\_pwrgood assertion will cause functional issues in MCI*

*Note: Internal means the signal is not directly exposed to the SOC. External means it is directly exposed for SOC to consume and connect.*

*Note: If a signal (like the clock) is combined with other IPs it is still listed as Ext.*

*Note: If a signal stays in the SS but will need SOC connection (AXI interfaces) due to the SS not instantiating a component (like an AXI interconnect) it is listed as Ext because the SOC will need to connect.*

*Note: Any port with known internal and external connections (i.e. agg\_error\_fatal) will have External/Internal with note in a different section on which ports are reserved for internal vs external use.*

**Table: MCI Clocks**

| Facing | Type | Width | Name | Clock | Description |
| :---- | :---- | :---- | :---- | :---- | :---- |
| External | Input | 1 | `clk` |  | MCI Clock. Connected to subsystem top level clk input.|
| External | Output | 1 | `mcu_clk_cg` |  | MCU clock gated when MCU in reset for RDC. Exposed as `cptra_ss_mcu_clk_cg_o` externally.|
| External | Output | 1 | `cptra_ss_rdc_clk_cg` |  | MCI SS clock gated when caliptra reset asserted for RDC. Should be used whenever there is a warm reset ->  cold reset crossing in design. Must be paired with `cptra_ss_rst_b_o` reset for proper gating. Exposed to SOC as `cptra_ss_rdc_clk_cg_o`|

**Table: MCI Resets**

| Facing   | Type   | Width | Name          | Description                                                                 |
|:-------- |:------ |:----- |:------------- |:-------------------------------------------------------------------------- |
| External | Input  | 1     | `mci_pwrgood` |  Active high power good indicator. Deepest reset domain for MCI.             |
| External | Input  | 1     | `mci_rst_b`   |  Active low asynchronous reset for MCI.                                      |
| External | Output | 1     | `cptra_ss_rst_b_o` | Active-low Caliptra SS reset. Delayed from `mci_rst_b` to stop `cptra_ss_rdc_clk_cg` and `mcu_clk_cg` before reset. In `scan_mode`, `mci_rst_b` controls this reset directly. |
| External | Output | 1     | `mcu_rst_b`   | Reset for MCU. When `scan_mode` is set, this is directly controlled by `mci_rst_b`. Exposed as `cptra_ss_mcu_rst_b_o` externally. |
| External | Output | 1     | `cptra_rst_b` | Reset for Caliptra. When `scan_mode` is set, this is directly controlled by `mci_rst_b`. Exposed as `cptra_ss_mci_cptra_rst_b_o` externally.  |

**Table: MCI AXI Interface**

| Facing   | Type      | Width | Name          | Description                      |
|:-------- |:--------- |:----- |:------------- |:-------------------------------- |
| External | interface |       | `s_axi_w_if`  | AXI subordinate write interface. Exposed to SOC as `cptra_ss_mci_s_axi_if_w_sub`|
| External | interface |       | `s_axi_r_if`  | AXI subordinate read interface. Exposed to SOC as `cptra_ss_mci_s_axi_if_r_sub`|


**Table: MCI Straps**

| Facing   | Type   | Width          | Name                      | Description                                                   |
|:-------- |:------ |:-------------- |:------------------------- | :------------------------------------------------------------- |
| External | Input  | `AXI_USER_WIDTH` | `strap_mcu_lsu_axi_user`   | AXI USER for MCU’s load/store unit. Exposed to SOC via `cptra_ss_strap_mcu_lsu_axi_user_i`                     |
| External | Input  | `AXI_USER_WIDTH` | `strap_mcu_ifu_axi_user`   | AXI USER for MCU’s instruction fetch unit.  Exposed to SOC via `cptra_ss_strap_mcu_ifu_axi_user_i`                  |
| External | Input  | `AXI_USER_WIDTH` | `strap_mcu_sram_config_axi_user`       | AXI USER populating MCU FW Image in MCU SRAM.  Exposed to SOC via `cptra_ss_strap_mcu_sram_config_axi_user_i`                                      |
| External | Input  | `AXI_USER_WIDTH` | `strap_mci_soc_config_axi_user`       | AXI USER with MCU privilages in MCI reg. Use for Romless config. 0x0: Disable 0xFFFFFFFF: Debug (all AXI users get this privilage). Exposed to SOC via `cptra_ss_strap_mci_soc_config_axi_user_i`                                        |
| External | Input  | 32             | `strap_mcu_reset_vector`  | Default reset vector for MCI. Can be overridden via MCI register write. Exposed to SOC via `cptra_ss_strap_mcu_reset_vector_i`|
| External | Input  | 32             | `ss_debug_intent`  | Debug intent strap. Captured into the read-only (over DMI) `SS_DEBUG_INTENT` register and OR'd with the MCU-writable `SS_DEBUG_INTENT_MCU` register to form the effective debug intent. |


**Table: MCI CG Controls**
| Facing   | Type   | Width          | Name                      | Description                                                   |
|:-------- |:------ |:-------------- |:------------------------- | :------------------------------------------------------------- |
| External | output    | 1     | `rdc_clk_dis`         | Clock disable for warm reset. Used to disable `cptra_ss_rdc_clk_cg_o` and `cptra_ss_mcu_clk_cg_o` clocks. Asserted a few clock cycles after `cptra_ss_rst_b_i` asserted and before `cptra_ss_rst_b_o` asserted. Deasserted a few clock cycles after `cptra_ss_rst_b_i` deasserted. Exposed as `cptra_ss_warm_reset_rdc_clk_dis_o` externally.   |
| External | output    | 1     | `early_warm_reset_warn`         | Early reset warn used to change security related signals to a safe value before reset is asserted. Needed since Caliptra Core clock gating is slightly after MCI clock gating/reset assertion. Example is the security_state fed from MCI to Caliptra Core. Exposed as `cptra_ss_early_warm_reset_warn_o` externally |
| External | output    | 1     | `fw_update_rdc_clk_dis`         | Clock disable for MCU reset. Used to disable `cptra_ss_mcu_clk_cg_o` clock. Asserted a few clock cycles before `cptra_ss_mcu_rst_b_o` is asserted. Deasserted when MCI boot sequencer switches out of `BOOT_RST_MCU` state. Exposed as `cptra_ss_mcu_fw_update_rdc_clk_dis_o` externally |



**Table: MCI MISC Interface**

| Facing            | Type      | Width | Name                  |  Description                                                                                                                                            |
|:------------------|:----------|:------|:----------------------|:-------------------------------------------------------------------------------------------------------------------------------------------------------|
| Internal/External | input | 1     | `mcu_sram_fw_exec_region_lock`     | `FW_EXEC_CTRL[2]` from Caliptra or SOC to indicate if there is a new MCU FW update avaialbe. Exposed to SOC as `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i`|
| External | input | 64     | `mci_generic_input_wires`     | Generic input wires SOC can use to interrupt MCU. Exposed to SOC as `cptra_ss_mci_generic_input_wires_i`|
| External | output | 64     | `mci_generic_output_wires`     | Generic output wires MCU can use to control SOC logic. Exposed to SOC as `cptra_ss_mci_generic_output_wires_o` |
| External | input | 1     | `mcu_no_rom_config`     | 1: No rom config enabled 0: No rom config. Exposed to SOC as `cptra_ss_mcu_no_rom_config_i` |

**Table: MCI MCU Interface**
| Facing            | Type      | Width | Name                  |  Description                                                                                                                                            |
|:------------------|:----------|:------|:----------------------|:-------------------------------------------------------------------------------------------------------------------------------------------------------|
| Internal | output | 32     | `mcu_reset_vector`     | MCU reset vector |
| External/Internal | output | 1 | `mcu_cpu_halt_req_o` | MCU halt request from MCI. Exposed to the SoC as `cptra_ss_mcu_halt_req_o`. |
| External/Internal | input | 1 | `mcu_cpu_halt_ack_i` | MCU halt ack input to MCI. Exposed to the SoC as `cptra_ss_mcu_halt_ack_i`. |
| External/Internal | input | 1     | `mcu_cpu_halt_status_i`     | MCU halt status, used by MCI boot FSM, and exposed as input to SOC as `cptra_ss_mcu_halt_status_i` |
| Internal | output | 1     | `mcu_dmi_core_enable`     | MCU DMI Core Enable |
| Internal | output | 1     | `mcu_dmi_uncore_enable`     | MCU DMI Uncore Enable |
| Internal | input | 1     | `mcu_dmi_uncore_en`     | MCU DMI Uncore Interface Enable |
| Internal | input | 1     | `mcu_dmi_uncore_wr_en`     | MCU DMI Uncore Interface Write Enable |
| Internal | input | 7     | `mcu_dmi_uncore_addr`     | MCU DMI Uncore Interface Address|
| Internal | input | 32    | `mcu_dmi_uncore_wdata`     | MCU DMI Uncore Interface Write Data |
| Internal | input | 32    | `mcu_dmi_uncore_rdata`     | MCU DMI Uncore Interface Read Data |
| Internal | input | 1     | `mcu_dmi_active`     | MCU DMI Interface Active |
| Internal | input | 1     | `mcu_dmi_active`     | MCU DMI Interface Active |
| Internal | input | 32 | `mcu_trace_rv_i_insn_ip     ` | MCU trace instruction|
| Internal | input | 32 | `mcu_trace_rv_i_address_ip  ` | MCU trace address |
| Internal | input | 1 | `mcu_trace_rv_i_valid_ip    ` | MCU trace valid |
| Internal | input | 1 | `mcu_trace_rv_i_exception_ip` | MCU trace exception|
| Internal | input | 5 | `mcu_trace_rv_i_ecause_ip   ` | MCU trace exception cause|
| Internal | input | 1 | `mcu_trace_rv_i_interrupt_ip` | MCU trace interrupt|
| Internal | input | 32 | `mcu_trace_rv_i_tval_ip     ` | MCU trace exception trap value |
| Internal | input | 32 | `cptra_trace_rv_i_insn_ip     ` | Caliptra core trace instruction (muxed with MCU trace) |
| Internal | input | 32 | `cptra_trace_rv_i_address_ip  ` | Caliptra core trace address |
| Internal | input | 1 | `cptra_trace_rv_i_valid_ip    ` | Caliptra core trace valid |
| Internal | input | 1 | `cptra_trace_rv_i_exception_ip` | Caliptra core trace exception|
| Internal | input | 5 | `cptra_trace_rv_i_ecause_ip   ` | Caliptra core trace exception cause|
| Internal | input | 1 | `cptra_trace_rv_i_interrupt_ip` | Caliptra core trace interrupt|
| Internal | input | 32 | `cptra_trace_rv_i_tval_ip     ` | Caliptra core trace exception trap value |
| Internal | output | 1 | `ss_dcls_en` | Caliptra core DCLS corruption-detection enable. Driven from MCI `HW_CAPABILITIES` (see [Caliptra Core DCLS Corruption-Detection Control](#caliptra-core-dcls-corruption-detection-control)); connects to the Caliptra core `ss_dcls_en` input. |

**Table: MCI Errors and Interrupts Interface**

| Facing | Type | Width | Name |  Description |
| :---- | :---- | :---- | :---- | :---- |
| Internal/External | input | 32 | `agg_error_fatal` | Fatal errors from other Caliptra SS IPs or other SOC entities fed into MCI’s aggregate error infrastructure and will be reflected for SOC consumption via the all\_error\_fatal output wire of MCI |
| Internal/External | input | 32 | `agg_error_non_fatal` | Non-fatal errors from other Caliptra SS IPs or other SOC entities fed into MCI’s aggregate error infrastructure and will be reflected for SOC consumption via the all\_error\_non\_fatal output wire of MCI. |
| External | Output | 1 | `all_error_fatal` | Fatal error interrupt for SOC consumption. Exposed as `cptra_ss_all_error_fatal_o` to SOC |
| External | Output | 1 | `all_error_non_fatal` | Non-fatal error interrupt for SOC consumption. Exposed as `cptra_ss_all_error_non_fatal_o` to SOC |
| Internal | Output | 1 | `mcu_timer_int` | MCU’s standard RISC-V MTIMER interrupt. |
| Internal | Output | 1 | `mci_intr` | MCI interrupt indication for MCU. This will be set when an unmasked interrupt occurs within MCI. This is a level interrupt and must be cleared by MCU firmware.     |
| Internal | Output | 1 | `nmi_intr` | Non-maskable interrupt for MCU. This is connected to the watchdog (WDT) timer within MCI and will be asserted when the wdt is in cascade mode and both timers timeout. It can only be cleared by asserting mci\_rst\_b. This interrupt is also fed into the all\_error\_fatal infrastructure for SOC consumption.  |
| Internal | Output | 32 | `mci_nmi_vector` | Non-maskable interrupt vector for MCU. This is controllable only by MCU FW.  |
| Internal | input | 1 | `cptra_mbox_data_avail` | Cptra mailbox data is available for SOC/MCU. Fed into MCI interrupts for MCU.  |
| Internal | input | 1 | `intr_otp_operation_done` | FC OTP operation done interrupt fed into MCI interrupts for MCU.  |
| Internal | output | 1 | `soc_mcu_mbox0_data_avail` | MCU MBOX0 data available for SOC.  |
| Internal | output | 1 | `soc_mcu_mbox1_data_avail` | MCU MBOX0 data available for SOC.  |


**Table: MCI LCC Bring Up Interface**

| Facing   | Type   | Width | Name          |  Description                                                                 |
|:-------- |:------ |:----- |:------------- |:-------------------------------------------------------------------------- |
| Internal | Input  | 1     | `lc_done`     | LCC initialization done response used by MCU boot sequencer to move to the next state. |
| Internal | Output | 1     | `lc_init`       | LCC initialization request asserted by the MCU boot sequencer after every MCI reset.  |

**Table: MCI FC Bring Up Interface**

| Facing   | Type   | Width | Name          | Description                                                                 |
|:-------- |:------ |:----- |:------------- |:-------------------------------------------------------------------------- |
| Internal | Input  | 1     | `fc_opt_done` | FC initialization done response used by MCU boot sequencer to move to the next state. |
| Internal | Output | 1     | `fc_opt_init`   | FC initialization request asserted by the MCU boot sequencer after every MCI reset.  |

**Table: MCU SRAM Interface**

| Facing   | Type      | Width                     | Name                     | Description                                                                      |
|:-------- |:--------- |:------------------------- |:------------------------ |:--------------------------------------------------------------------------------- |
| External | interface | `mci_mcu_sram_req_if`     | Data width is DATA+ECC. Address width shall be wide enough to address entire SRAM.     | MCU SRAM memory interface.                                                        |
| External | interface | `mci_mbox0_sram_req_if`   | Data width is DATA+ECC. Address width shall be wide enough to address entire SRAM.    | MBOX0 SRAM memory interface.                                                      |
| External | interface | `mci_mbox1_sram_req_if`   | Data width is DATA+ECC. Address width shall be wide enough to address entire SRAM.    | MBOX1 SRAM memory interface.                                                      |
| External | interface | `mci_mcu_rom_patch_sram_req_if` | Data width is DATA+ECC. Address width shall be wide enough to address entire SRAM. | MCU ROM patch SRAM memory interface.                                     |

**Table: MCI LCC Gasket Interface**

| Facing   | Type   | Width  | Name                                    | Description |
|:---------|:-------|:-------|:----------------------------------------|:-----------|
| Internal | Input  | Struct | `from_lcc_to_otp_program_i`             | These are the LCC port lists that program corressponding fuse partition for LCC     |
| Internal | Input  | Struct | `lc_dft_en_i`                           | LCC decoding signal, see LCC section   |
| Internal | Input  | Struct | `lc_hw_debug_en_i`                      | LCC decoding signal, see LCC section   |
| Internal | Input  | Struct | `from_otp_to_lcc_program_i`             | These ports comes from fuse partitions and show LCC's non-volatile state   |
| Internal | Input  | 1      | `ss_dbg_manuf_enable_i`                 | Caliptra Core enables manuf debug with this  |
| Internal | Input  | 64     | `ss_soc_dbg_unlock_level_i`             | Caliptra Core enables prod debug with this. Since there are multiple debug levels, the debug level is one-hot encoded to this port  |
| External | Output | 1      | `SOC_DFT_EN`                            | Masked LCC decoding signal, see LCC section. **Not guaranteed to be stable during scan mode.** Use to gate entry into scan mode only; see [DFT Reset Control](#mci-integration-requirements) for details.    |
| External | Output | 1      | `SOC_HW_DEBUG_EN`                       | Masked LCC decoding signal, see LCC section. **Not guaranteed to be stable during scan mode.** See [DFT Reset Control](#mci-integration-requirements) for details.  |
| Internal | Output | Struct | `security_state_o`                      | Caliptra Core's security state  |
| External | Input  | 1      | `FIPS_ZEROIZATION_PPD_i`                | Physical pin to trigger zeroization   |
| Internal | Output | 1      | `FIPS_ZEROIZATION_CMD_o`                | Masked zeroization command signal   |

## Memory Map	/ Address map

### Top Level Memory Map

| Internal Block | Address Offset (from base address) | End Address|
| :---- | :---- | :---- |
| CSRs | 0x0 | 0x1FFF |
| MCU Trace Buffer | 0x10000 | 0x1001F |
| MCU ROM Patch SRAM | 0x200000 | MCU ROM PATCH SRAM BASE + MCU_ROM_PATCH_SRAM_SIZE |
| Mailbox 0 | 0x400000| 0x7FFFFF |
| Mailbox 1 | 0x800000| 0xBFFFFF |
| MCU SRAM | 0xC00000 | MCU SRAM BASE + MCU_SRAM_SIZE |

### MCU SRAM Memory Map

MCU SRAM is split into 2 sections:

1. Updatable Execution Region
2. Protected Data Region

The two regions have different access protection. The size of the regions is dynamically changed via the `FW_SRAM_EXEC_REGION_SIZE` register in 4KB increments.


**Table: MCU SRAM Regions**

| MCU SRAM Region | Address Start Offset |
| :---- | :---- |
| Updatable Execution Region | 0x0 |
| Protected Region | FW\_SRAM\_EXEC\_REGION\_SIZE \* 1024 \* 4 |

*NOTE: FW\_SRAM\_EXEC\_REGION\_SIZE is base 0 meaning the minimum size for the Updatable Execution Region is 4KB.*

*NOTE: If FW\_SRAM\_EXEC\_REGION\_SIZE is the size of the SRAM, there is no protected Region.*

### MCU ROM Patch SRAM

A dedicated SRAM (`MCU_ROM_PATCH_SRAM_SIZE_KB`, offset 0x200000) that lets integrators patch a bug in MCU ROM on pre-production parts. MCU ROM copies a patch (for example from the vendor non-secret fuse partition) into this SRAM and fetches patch instructions from it. Hardware enforces the following so that a patched boot can never provision device identity or run in production:

| Rule | Enforcement |
| :---- | :---- |
| Write | MCU LSU only, full 32-bit words only, strictly sequential from offset 0 (hardware write pointer). Allowed only while the LC state is TEST_LOCKED0-6, TEST_UNLOCKED0-7 or DEV (valid, no LC fatal error) and Caliptra core has not yet left reset in the current power cycle. Both the MCI boot sequencer reset output and the Caliptra core reset input (`cptra_ss_mci_cptra_rst_b_i`) are checked. |
| Patch flag | Set by the first accepted write (write pointer != 0). The write pointer and flag are cleared only by cold reset (`cptra_ss_pwrgood_i`), not by warm reset. Stable before Caliptra core boots. Readable in `HW_FLOW_STATUS.mcu_rom_patch_active`. |
| Read / fetch | MCU LSU/IFU only (MCU ROM and MCU RT FW), only below the write pointer (words written by MCU ROM in the current power cycle) and only while the LC condition still holds. The patch stays usable across warm resets. Stale or preloaded SRAM content is never fetchable, and a patch cannot run after a DEV->PROD transition followed by a warm reset. |
| Release | If no patch was loaded in the current power cycle, once MCU RT FW is running (MCU released from reset with the FW exec region locked) any AXI user may read and write the SRAM as data memory, including partial writes. Instruction fetch is never allowed while released. A warm reset closes the SRAM again until MCU RT FW is running. A loaded patch is never released. |
| UDS/FE | While the patch flag is set, the obfuscated UDS and Field Entropy delivered to Caliptra core are zeroized, and the fuse controller filter discards DAI write and digest commands to the UDS and Field Entropy fuses. |
| Errors | Any other access returns an AXI error. Single-bit ECC errors are corrected. Double-bit ECC errors return an AXI error and set `HW_ERROR_FATAL.mcu_rom_patch_sram_ecc_unc`. The SRAM is not initialized by hardware: software must write a location before reading it. |

*NOTE: MCU ROM must only write this SRAM when a valid patch is present. Any write sets the patch flag, zeroizes the UDS/FE delivered to Caliptra core, and blocks UDS/FE provisioning until the next cold reset.*

*NOTE: MCU ROM must load the patch before writing `CPTRA_BOOT_GO`, one 32-bit word at a time in increasing address order starting at offset 0. Once Caliptra core leaves reset, the patch SRAM cannot be patched until the next cold reset. After a warm reset, MCU ROM must not reload the patch; it checks `HW_FLOW_STATUS.mcu_rom_patch_active` and fetches the patch loaded at cold boot.*

*NOTE: The patch SRAM must only be reachable through `cptra_ss_mcu_rom_patch_sram_req_if`. Integrators must not add any other path (e.g. DFT, BIST or SoC backdoor) that can write the SRAM contents.*

## MCI Integration Requirements

- **Connectivity, Clock & Reset, Constraints & Violations etc**

  - **AXI Parameters and AXI Interface Parameter Alignment**

    Due to SystemVerilog limitations MCI exposed both AXI parameters and AXI interfaces that are parameterized. Parameters between all AXI interface and the MCI AXI parameters must be consistent.

  - **AXI DATA\_WIDTH Limitation**

    MCI DATA\_WIDTH was only verified with a value of 32. If a different width is required the user will have to make internal MCI changes and no functionality is guaranteed.

  - **AXI ADDR\_WIDTH Limitation**

    AXI ADDR\_WIDTH must be wide enough to fully address the MCI address space.

  - **MCI Base Address Requirement**

    The base address assigned to MCI must align to the MCI total addressable space. This can be calculated based off of the MCU SRAM size since it is the last block in the MCI memory map.

      To calculate the base address alignment use the following calculation:

        bits = $clog2(MCU_SRAM_OFFSET + ((MCU_SRAM_SIZE_KB * 1024) - 1))

      MCU\_SRAM\_OFFSET can be found in the MCI’s [Top Level Memory Map](#top-level-memory-map).

    *Example:*

        MCU_SRAM_OFFSET = 0xC00000 (12582912 decimal)

        MCU_SRAM_SIZE_KB = 512 (512KB)

        bits = $clog2(12582912 + ((512 * 1024) - 1))

        bits = 24

        MCI base address would need to align to 0x80_0000

  - **Reset Synchronization**

    **MCI does not synchronize any resets inside the IP. It is expected all reset inputs are properly synchronized to the MCI clock domain before being passed to MCI.**

    All MCI reset outputs are synchronous to the MCI clock domain and if they are used in a different clock domain they shall be properly synchronized outside of MCI.

  - **DFT Reset Control**

    MCI input resets do not have any built-in DFT reset control for scan. It is the integrator’s responsibility to add any DFT controls outside of MCI before the reset is connected to MCI.

    Similar to Caliptra core - When `scan_mode` is set the MCI generated resets will be directly controlled by `mci_rst_b`. This gives DFT complete control of these resets within Caliptra SS.

    **Important: Scan mode is a destructive operation.** Once `scan_mode` is asserted and Caliptra assets are flushed, no guarantees can be made about the state of any signals coming out of the Caliptra Subsystem, including `SOC_DFT_EN` and `SOC_HW_DEBUG_EN`. These output signals are **not** guaranteed to remain stable during scan mode because scan data shifted into scannable flops can cause internal state (such as the LCC state translator outputs) to change unpredictably.

    Integrator must use `SOC_DFT_EN` to gate the SoC's entry into scan mode. `SOC_DFT_EN` is asserted in two cases:

    - **TEST_UNLOCKED and RMA:** The LCC asserts `DFT_EN`, which also asserts `SOC_DFT_EN`. These states are intended for full-chip scan, including the Caliptra Subsystem: TEST_UNLOCKED for early manufacturing test before secrets are provisioned, and RMA for failure analysis.
    - **MANUF, PROD, and PROD_END:** `SOC_DFT_EN` is asserted only after Caliptra grants a manufacturing or production debug unlock and SoC enables `SOC_DFT_EN` for that debug level through the MCI masking registers. Because secrets such as UDS and Field Entropy may already be provisioned in these states, scan enabled through `SOC_DFT_EN` must cover only the rest of the SoC and must not include the Caliptra Subsystem, which remains the SoC's Root of Trust.

    SoC identifies the case from the life-cycle state on `caliptra_ss_life_cycle_steady_state_o` (valid while `caliptra_ss_otp_state_valid_o` is asserted), or from `caliptra_ss_volatile_raw_unlock_success_o` after a volatile RAW unlock. SoC must sample this state together with `SOC_DFT_EN` when it latches the scan-entry decision. If SoC combines these signals with its own encodings, such as a legacy SoC life-cycle state, to derive the scan-entry decision, this combinational logic shall be implemented in fault-tolerant hardware.

    Integrator must **not** rely on `SOC_DFT_EN` or any other Caliptra Subsystem output remaining stable once scan mode is active. The SoC's DFT architecture is responsible for ensuring that its DFT control signals are driven in a stable manner during scan. For example, if `SOC_DFT_EN` is used to gate IJTAG or other DFT access, SoC must latch or otherwise stabilize the signal before entering scan mode.

    MCI uses `caliptra_prim_rst_mux2` to select between functional and scan resets. Its generic AND/OR implementation does not guarantee glitchless behavior after synthesis. Integrators must perform the technology-specific cell replacement and validation required by CSS_Tech_7.

  - **Integrator RTL modification requirements**

    MCI reuses synchronizer modules from Caliptra Core, including caliptra_prim_flop_2sync.sv. Integrators are required to replace these modules with technology-specific sync cells.

    MCI does not itself contain modules that need to be directly modified by the integrator.

  - **Late Binding interface signals**

    The interface signals `mci_generic_input_wires` and  `mci_generic_output_wires` are placeholders on the SoC interface reserved for late binding features. This may include any feature that is required for correct operation of the design in the final integrated SoC and that may not be accommodated through existing interface signaling (such as the mailbox).

    Each wire connects to a register in the MCI register bank through which communication to the MCU may be facilitated. Each of the generic wire signals is 64 bits in size.These signals are considered ASYNC and each of the 64 bits are considered separate adhoc signals. Meaning there is no bus synchronization which means the connections to this port need to be thoroughly thought through to ensure the MCU doesn’t drop any requests.

    Activity on any bit of the `mci_generic_input_wires` triggers a notification interrupt to the microcontroller indicating a bit toggle.

    The following tables describe the allocation of functionality on `mci_generic_input_wires` and `mci_generic_output_wires`. Bits not assigned to a function can be used by the SOC for their own needs. These generic wires could be reserved by CHIPS Alliance in future Caliptra drops. Any unused inputs shall be tied off to 0 and outputs left unconnected.

    **Table: MCI Generic Input Allocation**

    | Bits | Name | Description |
    | :---- | :---- | :---- |
    | 63:0 | RESERVED | No allocated function |

    **Table: MCI Generic Output Allocation**

    | Bits | Name | Description |
    | :---- | :---- | :---- |
    | 63:0 | RESERVED | No allocated function |

### Error Aggregation Connectivity Requirements

MCI aggregates all fatal and non-fatal errors for Caliptra SS via two ports `agg_error_fatal` and `agg_error_non_fatal`. These errors are:

1. Sent to MCU via interrupt
2. Sent to SOC via `all_error_fatal` or `all_error_non_fatal` MCI output ports

Errors connected to this infrastructure are required to be level signals. Pulses are not permitted.

MCU has the ability to independently mask these aggregated interrupts to its own interrupt and to the `all_error_fatal` and `all_error_non_fatal` output ports.

Aggregate error connections can be see in [Caliptra SS HW Spec: MCI Error Handling](./CaliptraSSHardwareSpecification.md#mci-error-handling).

### Subsystem Internal Fuse Controller Initialization Connectivity Requirements

During Caliptra SS bring up the MCI handshakes with the FC to do initialization. The flow is:

1. MCI: Assert lc\_init
2. FC: Assert lc\_done

Connections between MCI and FC are shown in the table below:

**Table: MCI to FC Init Connections**

| MCI Port | FC Port |
| ----- | ----- |
| fc\_opt\_init | pwr\_otp\_i.otp\_init |
| fc\_opt\_done | pwr\_otp\_o.otp\_done |

### Subsystem Internal Life Cycle Controller Initialization Connectivity Requirements

During Caliptra SS bring up the MCI handshakes with the LCC to do initialization. The flow is:

3. MCI: Assert fc\_opt\_init
4. FC: Assert fc\_opt\_done

Connections between MCI and LCC are shown in the table below:

**Table: MCI to LCC Init Connections**

| MCI Port | FC Port |
| ----- | ----- |
| lc\_init | pwr\_lc\_i.lc\_init |
| lc\_done | pwr\_lc\_o.lc\_done |

### MCI MCU Connectivity Requirements

The table below shows connections between MCI and MCU that are not part of other features:

**Table: MCI to MCU Connections**

| MCI Port | Direction | MCU Port | Description |
| ----- | :---: | ----- | ----- |
| mcu\_reset\_vector | \-\> | rst\_vec | Reset vector for MCU |
| nmi\_intr | \-\> | nmi\_intr | WDT interrupt for MCU |
| mcu\_nmi\_vector | \-\> | nmi\_vec | MCU nonmaskable interrupt vector |
| mcu\_rst\_b | \-\> | rst\_l | MCU reset |

### MCI Caliptra Core Connectivity Requirements

The table below shows connections between MCI and Caliptra Core that are not part of other features:

**Table: MCI to Caliptra Core Connections**

| MCI Port | Direction | Caliptra Port | Description |
| ----- | :---: | ----- | ----- |
| mcu\_sram\_fw\_exec\_region\_lock | \<- | ss\_generic\_fw\_exec\_ctrl\[2\] | Controls MCU SRAM protection and used to bring MCU into reset for hitless match. NOTE: connection is looped by SOC at top level allowing SOC to use their own register to control this input. This is needed if Caliptra is not used.  |
| cptra\_rst\_b | \-\> | cptra\_rst\_b | Reset for Caliptra. NOTE: Connection is looped by SOC at top level allowing for SOC to keep Caliptra in reset if not needed. |


### LCC Gasket Connectivity Requirements

Below are the connections needed between MCI and LCC for the Gasket functionality

**Table: LCC Gasket - MCI to LCC Connections**

| MCI Port | Direction | LCC Port | Description |
| ----- | :---: | ----- | ----- |
| from\_lcc\_to\_otp\_program\_i | \<- | lc\_otp\_program\_o | See [LCC Section](#Life-Cycle-Controller) |
| lc\_dft\_en\_i | \<- | lc\_dft\_en\_o | See [LCC Section](#Life-Cycle-Controller)|
| lc\_hw\_debug\_en\_i | \<- | lc\_hw\_debug\_en\_o | See [LCC Section](#Life-Cycle-Controller)|
| from\_otp\_to\_lcc\_program\_i | \<- | otp\_lc\_data\_i | See [LCC Section](#Life-Cycle-Controller) |

**Table: LCC Gasket - MCI to Caliptra Core Connections**

| MCI Port | Direction | Caliptra Core Port | Description |
| ----- | :---: | ----- | ----- |
| ss\_dbg\_manuf\_enable\_i | \<- | ss\_dbg\_manuf\_enable |  See [Caliptra Integration spec](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#soc-interface-definition)|
| ss\_soc\_dbg\_unlock\_level\_i | \<- | ss\_soc\_dbg\_unlock\_level | See [Caliptra Integration spec](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#soc-interface-definition)|
| security\_state\_o | \-\> | security\_state | See [LCC state translation table](CaliptraSSHardwareSpecification.md#lcc-interpretation-for-caliptra-core-security-states) |

**Table: LCC Gasket - MCI to Caliptra SS Port Connections**

| MCI Port | Direction | SS Port | Description |
| ----- | :---: | ----- | ----- |
| SOC\_DFT\_EN | \-\> | cptra_ss_soc_dft_en_o | SOC DFT enable see [DFT LC States](CaliptraSSHardwareSpecification.md#dft--dfd-lc-states)|
| SOC\_HW\_DEBUG\_EN | \-\> | cptra_ss_soc_hw_debug_en_o | SOC HW Debug Enable see: [DFD LC States](CaliptraSSHardwareSpecification.md#dft--dfd-lc-states) |

**Table: Fuse Zeroization Signals - Caliptra SS Port Connections to MCI to FC**

| MCI Port | Direction | SS Port |  FC Port | Description |
| ----- | :---: | ----- | ----- |----- |
| FIPS_ZEROIZATION_PPD_i| \<\- | cptra_ss_FIPS_ZEROIZATION_PPD_i | - |Zeroization enable see [Zeroization Process](CaliptraSSHardwareSpecification.md#zeroization-flow-for-secret-fuses)|
| FIPS_ZEROIZATION_CMD_o|  \-\> | - | FIPS_ZEROIZATION_CMD_i |Zeroization enable see [Zeroization Process](CaliptraSSHardwareSpecification.md#zeroization-flow-for-secret-fuses)|

### MCU SRAM Sizing Requirements

MCU SRAM size is set via the `MCU_SRAM_SIZE_KB` parameter.

The minimum size supported is 4KBs.

The maximum size supported is 2MBs.

 It is suggested the size is on a 4KB boundary since the split between the execution region and secure region is done via MCI CSR in 4KB increments.

 Standard size is 512KB.

The size of the SRAM should be determined based on:

1. MCU runtime image size
2. STACK
3. Large data structures or persistent logs maintained by MCU
4. .data/.bss sections
5. Any other data MCU plans on storing the the MCU SRAM.

Storage guidance for Execution vs Protected region are as follows:

* Execution
  * Executable Runtime Instructions for MCU
  * .data/.bss sections
  * STACK
* Protected
  * STACK
  * Incorruptible data structures
  * Persistent logs maintained by MCU

Access to MCU SRAM Execution Region is controlled by mcu\_sram\_fw\_exec\_region\_lock. Before MCU is brought out of reset for a hitless patch this signal must be asserted giving access to the MCU. Failure to do so will trigger an AXI access error since Caliptra will be the only entity allowed to access the SRAM until this signal is asserted.

### MCU MBOX SRAM Sizing Requirements

MCU MBOX SRAM size is set via `MCU_MBOX0_SIZE_KB` and `MCU_MBOX1_SIZE_KB` parameters

The MCU can be configured to implement up to 2 independent mailboxes with maximum fully addressable SRAM. sizes of up to 2 MB.  If they are configured sizes of 0, they will not be instantiated.

Size should be determined by:

1. Max MCU FW image size
2. Max size of other FW images Caliptra SS will handle

## Programming interface

### MCI Register Spec

[MCI Register Spec](https://chipsalliance.github.io/caliptra-ss/main/regs/?p=soc.mci_top)

### MCU Mailbox

Each mailbox can be used for secure and restricted communication between external SoC entities, the MCU, and Caliptra core.  This communication channel is essential for exchanging control messages, status updates, and other critical information that the MCU will use to monitor system boot, firmware updates, and security critical operations. Mailboxes are designed to ensure that only authorized entities can access and communicate through it, preserving the integrity and security of the SoC operations.

The mailboxes are generic with some specific protocols and legal operations/accesses to ensure their secured and restricted aspect. The command, statuses, and data that are intepreted by the MCU microcontroller (uC), Caliptra uC or other SoC agent are not defined or enforced in this specification.

The MCU uC can function as an intermediary between agents such as Caliptra uC
and other SoC agents. MCU MBOX SRAM has one exclusive owner at a time, and MCU
accesses the SRAM only while it is that owner. See
[MCU Mailbox MCU Access](./CaliptraSSHardwareSpecification.md#mcu-mailbox-mcu-access)
for the MCU CSR access rules used by the flows below. Software can observe the
current owner through `MBOX_HW_STATUS.SRAM_OWNER`.

The [Caliptra SS HW MCU Mailbox Spec](./CaliptraSSHardwareSpecification.md#mcu-mailbox) has more details about the specific registers and interrupts used in the mailbox flows.

#### MCU Mailbox Limited Trusted AXI users

If build-time integration straps are not used for configuring the trusted MBOX AXI users, then trusted users will need to configured with the following lockable MCI registers before MBOX can be used by SOC agents:

   - `MBOX*_VALID_AXI_USER`
   - `MBOX*_AXI_USER_LOCK`

See [Caliptra SS MCU Trusted AXI Users](./CaliptraSSHardwareSpecification.md#mcu-mailbox-limited-trusted-axi-users) for more details.

#### Reset

The mailboxes start locked by MCU to prevent any data leaks across warm reset.  MCU shall set `MBOX_DLEN` to MBOX SRAM size and write 0 to `MBOX_EXECUTE` to release the MBOX and wipe the MBOX SRAM.  This should be done before using or allowing use of the mailboxes.

#### MCU Mailbox Doorbell Command DLEN

An MBOX doorbell command has no data. When MBOX_DLEN = 0 and MBOX_EXECUTION is cleared, the clearing logic erases the entire MBOX SRAM. To avoid long delays caused by this clearing, firmware should set MBOX_DLEN = 1 when issuing doorbell commands.

#### MCU to SOC Target Flow

MCU uses
[`TARGET_USER`](./CaliptraSSHardwareSpecification.md#mcu-mailbox-target-user)
to identify the SOC Target.

```mermaid
sequenceDiagram
    accTitle: MCU requester to SOC receiver mailbox flow
    accDescr: MCU stages a request, grants exclusive SRAM ownership to a selected SOC receiver, receives target status, and releases the mailbox for zeroization.
    autonumber
    participant MCU
    participant MBOX as MCU MBOX
    participant SOC as SOC Target

    MCU->>MBOX: Read LOCK
    MBOX-->>MCU: 0, lock granted and owner=ROOT (MCU)
    MCU->>MBOX: Write SRAM, DLEN, and CMD
    MCU->>MBOX: Write TARGET_USER=SOC
    MCU->>MBOX: Write TARGET_USER_VALID=1
    MCU->>MBOX: Write EXECUTE=1
    Note over MBOX,SOC: owner=SOC
    alt Target uses the subsystem sideband wire
        MBOX-)SOC: cptra_ss_soc_mcu_mbox*_data_avail asserts
    else MCU notifies the Target directly
        MCU->>SOC: Sideband notification, for example a mailbox command
    end
    SOC->>MBOX: Process or update SRAM and DLEN
    SOC->>MBOX: Write terminal TARGET_STATUS
    Note over MCU,MBOX: owner=ROOT (MCU). HW clears TARGET_USER and TARGET_USER_VALID
    MBOX-)MCU: notif_mbox*_target_done interrupt
    MCU->>MBOX: Read TARGET_STATUS
    MCU->>MBOX: Write EXECUTE=0
    Note over MBOX: SRAM zeroizes through maximum DLEN, then LOCK clears
```

#### SOC Requester to MCU Flow

```mermaid
sequenceDiagram
    accTitle: SOC sender to MCU mailbox flow
    accDescr: A SOC sender stages a command, transfers exclusive SRAM ownership to the root agent, typically MCU, polls command status, reads the response, and releases the mailbox.
    autonumber
    participant SOC as SOC Requester
    participant MBOX as MCU MBOX
    participant MCU

    SOC->>MBOX: Read LOCK
    MBOX-->>SOC: 0, lock granted and owner=SOC
    SOC->>MBOX: Write SRAM, DLEN, and CMD
    SOC->>MBOX: Write EXECUTE=1
    Note over SOC,MBOX: owner=ROOT (MCU)
    MBOX-)MCU: notif_mbox*_cmd_avail interrupt
    par Requester polls while MCU processes
        loop While CMD_STATUS is BUSY
            SOC->>MBOX: Read CMD_STATUS
            MBOX-->>SOC: BUSY
        end
    and MCU handles request
        MCU->>MBOX: Process request and prepare response
        MCU->>MBOX: Write non-BUSY CMD_STATUS
    end
    Note over SOC,MBOX: owner=SOC
    SOC->>MBOX: Read response SRAM and DLEN
    SOC->>MBOX: Write EXECUTE=0
    Note over MBOX: SRAM zeroizes through maximum DLEN, then LOCK clears
```

#### SOC Requester to SOC Target Communication Flow (MCU as intermediary)

The Target may be a SOC agent or the Caliptra AXI user used for external
staging DMA.

```mermaid
sequenceDiagram
    accTitle: SOC sender routed through MCU to a target
    accDescr: Exclusive SRAM ownership moves from a SOC sender to the root agent, typically MCU, to a selected target, back to the root agent, and finally to the original sender.
    autonumber
    participant REQ as SOC Requester
    participant MBOX as MCU MBOX
    participant MCU
    participant TGT as SOC or Caliptra Target

    REQ->>MBOX: Read LOCK and stage SRAM, DLEN, CMD
    Note over REQ,MBOX: owner=SOC Requester
    REQ->>MBOX: Write EXECUTE=1
    Note over MCU,MBOX: owner=ROOT (MCU)
    MBOX-)MCU: notif_mbox*_cmd_avail interrupt
    MCU->>MBOX: Validate command, range, and target identity
    MCU->>MBOX: Write TARGET_USER=TGT
    MCU->>MBOX: Write TARGET_USER_VALID=1
    Note over MBOX,TGT: owner=Target
    MCU->>TGT: Sideband notification, for example a Caliptra mailbox command
    Note over MBOX,TGT: No MCU MBOX interrupt or data-avail wire asserts here
    TGT->>MBOX: Process or update SRAM and DLEN
    TGT->>MBOX: Write terminal TARGET_STATUS
    Note over MCU,MBOX: owner=ROOT (MCU). HW clears TARGET_USER and TARGET_USER_VALID
    MBOX-)MCU: notif_mbox*_target_done interrupt
    MCU->>MBOX: Read TARGET_STATUS and finalize response
    MCU->>MBOX: Write non-BUSY CMD_STATUS
    Note over REQ,MBOX: owner=SOC Requester
    REQ->>MBOX: Read CMD_STATUS and response
    REQ->>MBOX: Write EXECUTE=0
    Note over MBOX: SRAM zeroizes through maximum DLEN, then LOCK clears
```

`TARGET_STATUS` and `CMD_STATUS` are
[separate handshakes](./CaliptraSSHardwareSpecification.md#mcu-mailbox-status-registers).
The Requester regains ownership only after MCU writes non-BUSY `CMD_STATUS`.

Because the SOC Requester holds the lock in this flow, the
`cptra_ss_soc_mcu_mbox*_data_avail` wire stays deasserted when MCU programs
the target configuration. The Target learns that it owns the SRAM only through
the sideband notification, so MCU shall write `TARGET_USER`, set
`TARGET_USER_VALID`, and then send the notification.

### MCU JTAG/DMI Access

![](images/MCI-DMI-Interface.png)

MCI provides access JTAG security for MCU. Detailed debug architecture can be found in [MCI debug spec](./CaliptraSSHardwareSpecification.md#mci-debug). Some notes about MCI debug arcitecture:

1. MCI registers are accessed via the MCU DMI uncore address space.
2. Limited MCU JTAG access is provided to MCI DMI registers by setting `cptra_ss_debug_intent_i`
3. Full access to MCU core and uncore DMI registers is restricted to LCC unlocked mode.


#### MCU SRAM JTAG Access

MCU SRAM is fully accessable via MCU JTAG. MCU must be halted before accessing MCU SRAM via JTAG otherwise collisions between AXI and JTAG will result in errors and corrupted data.


### MCU Trace Buffer

![](images/MCI-MCU-Trace-Buffer-Diagram.png)

MCI hosts the MCU trace buffer. The full trace buffer spec is [here](./CaliptraSSHardwareSpecification.md#mcu-trace-buffer). High level notes about trace buffer:

1. It can only be accessed when debug unlocked
2. It can be accessed via AXI or DMI
3. Traces can be disabled via a RISC-V control register
4. Traces are sticky and persist through warm reset
5. The trace buffer can hold a total of 64 traces

### MCU Halt Ack Interface

Caliptra SS exposed the MCU halt ack handshake to enable [MCU No Rom Config](#mcu-no-rom-config).

If the SOC does not support MCU No Rom Config Caliptra SS requires the signals to be looped back.

| Caliptra SS port              | Direction | Connection |
| -----                         | :---:     | ----- |
| `cptra_ss_mcu_halt_status_o`  | output    | `cptra_ss_mcu_halt_status_i` |
| `cptra_ss_mcu_halt_status_i`  | input     | `cptra_ss_mcu_halt_status_o` |
| `cptra_ss_mcu_halt_ack_o`     | output    | `cptra_ss_mcu_halt_ack_i` |
| `cptra_ss_mcu_halt_ack_i`     | input     | `cptra_ss_mcu_halt_ack_o` |
| `cptra_ss_mcu_halt_req_o`     | output    | Unused by SOC |

If the SOC supports MCU No Rom Config the SOC must drive the halt_ack/status during the first Caliptra SS boot out of Cold Reset since MCU is still in reset. It shall give control back to MCU after it has completed the initial halt handshake as specified in [MCU No ROM Config flow](#mcu-no-rom-config). The recommended connections if MCU No Rom Config is supported:


| Caliptra SS port              | Direction | Connection |
| -----                         | :---:     | ----- |
| `cptra_ss_mcu_halt_status_o`  | output    | `cptra_ss_mcu_halt_status_i` |
| `cptra_ss_mcu_halt_status_i`  | input     | `cptra_ss_mcu_halt_status_o` ORed with SOC control |
| `cptra_ss_mcu_halt_ack_o`     | output    | `cptra_ss_mcu_halt_ack_i` |
| `cptra_ss_mcu_halt_ack_i`     | input     | `cptra_ss_mcu_halt_ack_o` ORed with SOC control |
| `cptra_ss_mcu_halt_req_o`     | output    | Used to enable/disable the SOC control of ack/status |

## Sequences : Reset, Boot,

### MCI Debug Lock Status

MCI exposed the debug state of the chip to MCU via an interrupt `notif_debug_locked_sts` and a status register `SECURITY_STATE.debug_locked`. There is no defined use case for this feature at subsystem level, unlike in Caliptra where security assets are cleared when entering debug locked state. Therefore, it is recommended this interrupt remains disabled using `notif_debug_locked_en`.

If there is a need to use debug state the recommended flow to avoid missing a debug locked transition is:

1. Out of reset MCU W1C `notif_debug_locked_sts`
2. MCU reads `SECURITY_STATE.debug_locked` and acts on the value seen
3. MCU enables the interrupt using `notif_debug_locked_en`

### MCI Boot Sequencer

MCU ROM, or the trusted SOC configuration agent in [MCU No ROM Config](#mcu-no-rom-config), must follow the [streaming boot interface selection and locking requirements](CaliptraSSHardwareSpecification.md#subsystem-boot-finite-state-machine-css-bootfsm) before writing `CPTRA_BOOT_GO.go` to release Caliptra from reset.

The diagram below shows the MCI boot FSM in normal functional operation (`scan_mode == 0`). Circles name the encoded states; state actions are listed below. Edge labels name signals unless marked with `*`, which identifies a descriptive label or condition rather than a signal. The small unlabeled dots combine and route the ROM-selection branches without adding states or clock cycles. The reset and detached error-entry arrows are annotations, not additional states.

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
| `Warm / power-good reset*` | Global reset entry: internal `warm_reset` forces idle on a clock edge, or `mci_pwrgood = 0` asynchronously resets the FSM |
| `Bad FSM register value*` | The state register contains an unused encoding; selects BOOT\_ERROR unless overridden by reset |
| `warm_reset` | Active-high, synchronized and delayed indication of active-low `cptra_ss_rst_b_i` (`mci_rst_b` inside MCI) |

The MCI is responsible for bringing up the Caliptra SS. This is done via the MCI Boot Sequencer. The primary job of this FSM is to:

1. Initialize the fuse controller
2. Initialize the life cycle controller
3. Allow a breakpoint for debug intervention before MCU or Caliptra are out of reset
4. Bring MCU out of reset
5. Bring Caliptra out of reset
6. Control MCU reset for hitless updates

#### Breakpoint Flow

The SOC can halt the MCI Boot Sequencer via the `mcu_boot_seq_brkpoint` port. When set to 1 it will cause the MCI Boot Sequence to halt after it has initialized both FC and LCC.

This port shall be set and stable before `mcu_rst_b` is deasserted. Failure to do so will mean the breakpoint might be missed by MCI Boot Sequencer.

Once in BOOT_BREAKPOINT a user can use MCU JTAG to configure MCI other components within the Caliptra SS for debug.

One known usecase for the breakpoint is to bypass the ROM and jump to a debug image in MCU SRAM.

To proceed after a breakpoint the SOC must write the `MCI_BOOTFSM_GO.go` register via AXI or MCI DMI port.

#### MCU No ROM Config

Caliptra SS supports booting without a MCU ROM. This configuration exists to support integrated chiplet solutions where a primary chiplet would be responsible for booting secondary chiplets. To enable this configuration the SOC must:

1. `cptra_ss_mcu_no_rom_config_i` set to 1
2. `cptra_ss_strap_mci_soc_config_axi_user_i` set to a trusted user other than MCU; only this agent may access Caliptra directly while MCU is held in reset for bootstrap
3. `cptra_ss_mcu_halt_status_i` connected to `cptra_ss_mcu_halt_status_o` ORed with SOC control
4. `cptra_ss_mcu_halt_ack_i` connected to `cptra_ss_mcu_halt_ack_o` ORed with SOC control
5. (optional) `cptra_ss_strap_mcu_reset_vector_i` set to known starting address in MCU SRAM

The expected boot sequence is:

1. MCI brought out of reset
2. MCI boot FSM progresses to `WAIT_FOR_CPTRA_BOOT_GO`
3. Trusted SOC agent does configuration MCU ROM typically executes. See [CSS HW spec](./CaliptraSSHardwareSpecification.md#subsystem-boot-finite-state-machine-css-bootfsm)
4. Trusted SOC agent sets `CPTRA_BOOT_GO.go` bringing Caliptra out of reset
5. Trusted SOC agent executes [MCU FW Boot Update](#mcu-fw-boot-update) with Caliptra
  - When SOC agent sees `notif_cptra_mcu_reset_req_sts` set by Caliptra, SOC will see `cptra_ss_mcu_halt_req_o` asserted by MCI Boot FSM. SOC must assert `cptra_ss_mcu_halt_status_i` and `cptra_ss_mcu_halt_ack_i` back to MCI. When SOC sees `cptra_ss_mcu_halt_req_o` deassert SOC shall give full control of these signals back to MCU.
  - See [MCU Halt Ack Interface](#mcu-halt-ack-interface) for recommended connections.

During step 5 MCU will be brought out of reset and start executing from MCU SRAM.

Integration Requirements:
* For compliance with CSS_Axi_15, only the designated trusted SoC configuration agent identified by `cptra_ss_strap_mci_soc_config_axi_user_i` may access Caliptra directly while MCU is held in reset for bootstrap.
* The SoC should revoke the trusted configuration agent's direct access to Caliptra when MCU reset is released
* After MCU reset is released, subsequent SoC requests to Caliptra must go through MCU


#### No Caliptra Core Config

If an SOC does not need Caliptra and wants to use a different entity to service MCU FW updates the SOC can:

1. Tie `cptra_ss_rst_b_i` to 0
2. Leave `cptra_ss_rst_b_o` unused
3. Set `cptra_ss_strap_mcu_sram_config_axi_user_i` to a trusted user
   - Gives SOC agent access to MCU SRAM allowing it to populate it with a FW image.
4. `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i` controlled by the trusted user instead of Caliptra
   - Gives SOC agent reset request control of MCU.
5. Leave `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_o` unused

Connectivity requirements can be found in [FW Execution Control Connections](#fw-execution-control-connections) and [Caliptra Core Reset Control](#caliptra-core-reset-control)

### Reset Ordering

The following table defines the order in which resets can get asserted. A "\>\>" in a cell at row X and column Y indicates that if the reset in row X is asserted, the reset in row Y is also asserted. For the rest of the cells (in which symbol "\>\>" is not present) the preceding assumption is not true and so the paths between those resets are potential RDC violations. The "N/A" cells are ignored because they are between the same resets.

**Table: MCI Reset Ordering**

|  | mci\_pwrgood | mci\_rst\_b | mcu\_rst\_b | cptra\_rst\_b |
| :---- | :---- | :---- | :---- | :---- |
| **mci\_pwrgood** | N/A | \>\> | \>\> | \>\> |
| **mci\_rst\_b** |  | N/A | \>\> | \>\> |
| **mcu\_rst\_b** |  |  | N/A |  |
| **cptra\_rst\_b** |  |  |  | N/A |


### MCU FW Update Flows
The hitless flow is described in full in [Caliptra Top Spec](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#subsystem-support-for-hitless-updates). The [Caliptra SS HW Spec](./CaliptraSSHardwareSpecification.md#mcu-hitless-update-handshake) spec gives details about the registers used in these flow. This section is meant to elaborate on how to use the given HW to meet the architectural spec.

Registers relevant to these flows:
- Caliptra
   - ```SS_GENERIC_FW_EXEC_CTRL[0].go[2]```
- MCI
   - ```RESET_STATUS.mcu```
   - ```MCU_RESET_REQ```
   - ```RESET_REASON```
   - ```notif_cptra_mcu_reset_req_sts```

#### MCU FW Boot Update

First MCU FW Update after a Cold Reset.

1. Out of Cold Boot Caliptra has access to MCU SRAM since ```FW_EXEC_CTRL[2]``` is reset to 0.
2. MCU ROM should use ```notif_cptra_mcu_reset_req_sts``` interrupt to know when Caliptra has a FW image for MCU. MCU ROM can either poll or enable the interrupt.
3. Caliptra sets MCI's ```RESET_REASON.FW_BOOT_UPD_RESET``` and Caliptra's ```FW_EXEC_CTRL[2]``` indicating a FW image is ready for MCU in MCU SRAM.
4. MCU sees request from Caliptra and shall clear the interrupt status.
5. MCU sets ```RESET_REQUEST.mcu_req``` in MCI to request a reset.
6. MCI does an MCU halt req/ack handshake to ensure the MCU is idle
7. MCI asserts MCU reset (min reset time for MCU is until MIN_MCU_RST_COUNTER overflows)
8. MCU is brought out of reset and checks MCI's ```RESET_REASON```
9. MCU jumps to MCU SRAM

#### MCU Hitless FW Update

Subsequent MCU FW Update after FW Boot Update.

1. MCU FW should use ```notif_cptra_mcu_reset_req_sts``` interrupt to know when Caliptra has a FW image for MCU. MCU FW can either poll or enable the interrupt.
2. Caliptra clears ```FW_EXEC_CTRL[2]``` indicating a FW image is ready for MCU.
3. MCU sees request from Caliptra and shall clear the interrupt status.
4. MCU sets ```RESET_REQUEST.mcu_req``` in MCI to request a reset.
5. MCI does an MCU halt req/ack handshake to ensure the MCU is idle
6. MCI asserts MCU reset (min reset time for MCU is until MIN_MCU_RST_COUNTER overflows)
7. Caliptra will wait until ```RESET_STATUS.MCU_RESET_STS``` is set to indicate that reset is complete.
8. Caliptra will then have access to MCU SRAM Updatable Execution Region and update the FW image.
9. Caliptra sets ```RESET_REASON.FW_HITLESS_UPD_RESET```
10. Caliptra sets ```FW_EXEC_CTRL[2]```
11. MCU is brought out of reset and checks MCI's ```RESET_REASON```
12. MCU jumps to MCU SRAM

#### MCU Warm Reset FW Update

Caliptra SS reset toggle without powergood toggle.

**IMPORTANT** - Can only happen after both Caliptra Core and MCU have loaded mutable firmware. Otherwise only Cold Reset is allowed.
1. MCU ROM comes out of reset and sees ```WARM_RESET```. It cannot jump to MCU SRAM since it is locked and needs Caliptra to unlock.
2. MCU ROM brings Caliptra out of reset
3. Caliptra sees Warm Reset and starts executing from its ICCM (SRAM image)
4. Caliptra clears MCI's ```RESET_REASON.WARM_RESET``` and sets ```RESET_REASON.FW_BOOT_UPD_RESET```
5. Caliptra sets ```FW_EXEC_CTRL[2]```
6. MCU sees request from Caliptra and shall clear the interrupt status.
7. MCU sets ```RESET_REQUEST.mcu_req``` in MCI to request a reset.
8. MCI does an MCU halt req/ack handshake to ensure the MCU is idle
9. MCI asserts MCU reset (min reset time for MCU is until MIN_MCU_RST_COUNTER overflows)
10. MCU is brought out of reset and checks MCI's ```RESET_REASON```
11. MCU jumps to MCU SRAM


### Error Flows

- **Example all\_error\_fatal Flow**

Below is an example flow an SOC can follow that would properly clear all interrupts for all\_error\_fatal:

Setup assumes all interrupts to MCU and all\_error\_fatal are enabled via MCI CSRs

1. agg\_error\_fatal bit 0 is asserted by an IP
   1. error\_agg\_error\_fatal0\_sts for MCU will be asserted
   2. agg\_error\_fatal0 for SOC all\_error\_fatal will be asserted
2. MCU:
   1. Interrupted via mci\_intr
   2. Takes action on error
      1. This could just be a loop waiting for a reset as fatal errors typically need a system wide reset.
   3. Waits for interrupt source to be cleared see SOC steps
   4. W1C error\_agg\_error\_fatal0\_sts to clear the interrupt
3. SOC:
   1. Interrupted via all\_error\_fatal
   2. Takes action on error
      1. Could be logging or resetting of the SOC
   3. Clears the source of the error causing agg\_error\_fatal\[0\] to be cleared
   4.  W1C agg\_error\_fatal0
4. At this point all interrupt registers within MCI register bank are cleared but all\_error\_fatal is still asserted.
5. Reset MCI via mci\_rst\_b
   1. Clears the all\_error\_fatal output port

**Boot-FSM exception:** HW\_ERROR\_FATAL.fsm\_error cannot be masked and must be handled by the SOC. Follow the reset-then-clear recovery in [Boot FSM Error Reset Behavior](#boot-fsm-error-reset-behavior), rather than the clear-then-reset order in the generic flow above.

- **Example all\_error\_non\_fatal Flow**

Below is an example flow an SOC can follow that would properly clear all interrupts for all\_non\_error\_fatal:

Setup assumes all interrupts to MCU and all\_error\_non\_fatal are enabled via MCI CSRs

1. agg\_error\_fatal bit 0 is asserted by an IP
   1. notif\_agg\_error\_fatal0\_sts for MCU will be asserted
   2. agg\_error\_non\_fatal0 for SOC all\_error\_non\_fatal will be asserted
2. MCU:
   1. Interrupted via mci\_intr
   2. Takes action on error
      1. Could just be a logging of the non-fatal error
   3. Waits for interrupt source to be cleared see SOC steps
   4. W1C notif\_agg\_error\_fatal0\_sts to clear the interrupt
3. SOC:
   1. Interrupted via all\_error\_non\_fatal
   2. Takes action on error
      1. Could be logging or resetting of the SOC
   3. Clears the source of the error causing agg\_error\_non\_fatal\[0\] to be cleared
   4.  W1C agg\_error\_non\_fatal0
4. Once MCU and SOC have finished their flows all interrupts will be cleared

See [MCI error handling](./CaliptraSSHardwareSpecification.md#mci-error-handling) for more details on MCI error infrastructure.

## Other requirements

# I3C core

## Overview

The I3C core in the Caliptra Subsystem is an I3C target composed of two separate I3C targets:
1. **Main target** : Main target is responsible for any flows other than recovery or streaming boot.
2. **Recovery target** : Recovery target is dedicated to streaming boot / recovery interface.

The I3C core integrates with an AXI interconnect, allowing AXI read and write transactions to access I3C registers. For details on the core’s internal registers and functionality, see:
  - [I3C Core Documentation](https://chipsalliance.github.io/i3c-core/)
  - [Caliptra Subsystem Hardware Specification Document](CaliptraSSHardwareSpecification.md)
  - [I3C Core Registers](https://github.com/chipsalliance/i3c-core/tree/main/src/rdl)

The I3C core can be configured as an [AXI Recovery interface](CaliptraSSHardwareSpecification.md#axi-streaming-boot-recovery-interface). In this mode, the I3C endpoint is disabled as all internal FIFOs are repurposed for the recovery stream.

**IMPORTANT**:
- **Static Configuration**: The I3C core must be statically configured during the MCU boot flow as either an I3C Target or an AXI Recovery Interface. This selection is mutually exclusive and cannot be changed dynamically.
- **Dual-Functionality**: If the SoC requires both AXI Recovery and standard I3C Target functionality, SoC can choose to reuse the Caliptra I3C core and configure it in "AXI Streaming boot" mode and it must be instantiated outside of Caliptra SS. To emphasize, this is NOT an I3C block when configured to AXI streaming boot mode.

## Integration Considerations

- Connections
  - Connection to AXI interface
  - GPIO connection to I3C Host (VIP or RTL)

## Parameters and defines

The table lists the fixed values and derivations used by the subsystem's
`i3c_wrapper` instance in `src/integration/rtl/caliptra_ss_top.sv`, rather than
the standalone core's default parameter values. These settings are not exposed
as separate I3C configuration parameters or defines on `caliptra_ss_top`.
The AXI widths follow the connected `cptra_ss_i3c_s_axi_if_w_sub` interface;
the width of each privileged-ID entry also follows its `awuser` field.

| Parameter | Subsystem value or derivation | Description |
|-----------|------------------------------|-------------|
| `UseAxi` | 1 | Select the AXI frontend |
| `AhbDataWidth` | 64 | Data width of the unused AHB frontend |
| `AhbAddrWidth` | 18 | Address width of the unused AHB frontend |
| `AxiDataWidth` | `$bits(cptra_ss_i3c_s_axi_if_w_sub.wdata)` | Derived from the connected interface's data width |
| `AxiAddrWidth` | `$bits(cptra_ss_i3c_s_axi_if_w_sub.awaddr)` | Derived from the connected interface's address width; CSR address width remains fixed at 12 |
| `AxiUserWidth` | `$bits(cptra_ss_i3c_s_axi_if_w_sub.awuser)` | Derived from the connected interface's USER width |
| `AxiIdWidth` | `$bits(cptra_ss_i3c_s_axi_if_w_sub.awid)` | Derived from the connected interface's ID width |
| `EnableIdFiltering` | 1 | Include AXI USER filtering; runtime control is provided by `cptra_i3c_axi_user_id_filtering_enable_i` |
| `NumPrivIds` | `caliptra_ss_top_pkg::I3cNumPrivIds` (4) | Fixed package localparam in `src/integration/rtl/caliptra_ss_top_pkg.sv`; spare slots repeat authorized users |
| `CmdFifoDepth` | 64 | Command FIFO depth |
| `RespFifoDepth` | 64 | Response FIFO depth |
| `RxFifoDepth` | 64 | Receive FIFO depth |
| `TxFifoDepth` | 64 | Transmit FIFO depth |
| `IbiFifoDepth` | 64 | IBI FIFO depth |
| `IbiFifoExtSize` | 0 | Disable extended IBI FIFO size |
| `DatDepth` | 128 | DAT memory depth |
| `DctDepth` | 128 | DCT memory depth |
| `DisableLoopback` | 0 | Loopback-disable setting |
| `DatAw` | 7 | DAT memory address width |
| `DctAw` | 7 | DCT memory address width |
| `CsrAddrWidth` | 12 | CSR address width |
| `CsrDataWidth` | 32 | CSR data width |


## Interface

| Signal                            | Direction | Width                     | Description                                                          |
|-----------------------------------|----------:|---------------------------|----------------------------------------------------------------------|
| `clk_i`                           | input     | 1 bit                     | Clock input                                                          |
| `rst_ni`                          | input     | 1 bit                     | Active-low reset                                                     |
| `araddr_i`                        | input     | [AxiAddrWidth-1:0]        | AXI read address                                                     |
| `arburst_i`                       | input     | 2 bits                    | AXI read burst type                                                  |
| `arsize_i`                        | input     | 3 bits                    | AXI read transfer size                                               |
| `arlen_i`                         | input     | 8 bits                    | AXI read burst length                                                |
| `aruser_i`                        | input     | [AxiUserWidth-1:0]        | AXI read user signal                                                 |
| `arid_i`                          | input     | [AxiIdWidth-1:0]          | AXI read transaction ID                                              |
| `arlock_i`                        | input     | 1 bit                     | AXI read lock signal                                                 |
| `arvalid_i`                       | input     | 1 bit                     | AXI read address valid                                               |
| `arready_o`                       | output    | 1 bit                     | AXI read address ready                                               |
| `rdata_o`                         | output    | [AxiDataWidth-1:0]        | AXI read data                                                        |
| `rresp_o`                         | output    | 2 bits                    | AXI read response                                                    |
| `rid_o`                           | output    | [AxiIdWidth-1:0]          | AXI read transaction ID (response)                                   |
| `rlast_o`                         | output    | 1 bit                     | AXI read last signal                                                 |
| `rvalid_o`                        | output    | 1 bit                     | AXI read valid                                                       |
| `rready_i`                        | input     | 1 bit                     | AXI read ready                                                       |
| `awaddr_i`                        | input     | [AxiAddrWidth-1:0]        | AXI write address                                                    |
| `awburst_i`                       | input     | 2 bits                    | AXI write burst type                                                 |
| `awsize_i`                        | input     | 3 bits                    | AXI write transfer size                                              |
| `awlen_i`                         | input     | 8 bits                    | AXI write burst length                                               |
| `awuser_i`                        | input     | [AxiUserWidth-1:0]        | AXI write user signal                                                |
| `awid_i`                          | input     | [AxiIdWidth-1:0]          | AXI write transaction ID                                             |
| `awlock_i`                        | input     | 1 bit                     | AXI write lock signal                                                |
| `awvalid_i`                       | input     | 1 bit                     | AXI write address valid                                              |
| `awready_o`                       | output    | 1 bit                     | AXI write address ready                                              |
| `wdata_i`                         | input     | [AxiDataWidth-1:0]        | AXI write data                                                       |
| `wstrb_i`                         | input     | [AxiDataWidth/8-1:0]      | AXI write strobe                                                     |
| `wlast_i`                         | input     | 1 bit                     | AXI write last                                                       |
| `wvalid_i`                        | input     | 1 bit                     | AXI write valid                                                      |
| `wready_o`                        | output    | 1 bit                     | AXI write ready                                                      |
| `bresp_o`                         | output    | 2 bits                    | AXI write response                                                   |
| `bid_o`                           | output    | [AxiIdWidth-1:0]          | AXI write transaction ID (response)                                  |
| `bvalid_o`                        | output    | 1 bit                     | AXI write response valid                                             |
| `bready_i`                        | input     | 1 bit                     | AXI write response ready                                             |
| `scl_i`                           | input     | 1 bit                     | I3C clock input                                                      |
| `sda_i`                           | input     | 1 bit                     | I3C data input                                                       |
| `scl_o`                           | output    | 1 bit                     | I3C clock output                                                     |
| `sda_o`                           | output    | 1 bit                     | I3C data output                                                      |
| `scl_oe`                          | output    | 1 bit                     | I3C clock output enable                                              |
| `sda_oe`                          | output    | 1 bit                     | I3C data output enable                                               |
| `sel_od_pp_o`                     | output    | 1 bit                     | Open-drain / push-pull selection (digital output)                    |
| `i3c_scl_io`                      | inout     | 1 bit (else)              | I3C clock line (analog/digital)                                      |
| `i3c_sda_io`                      | inout     | 1 bit (else)              | I3C data line (analog/digital)                                       |
| `recovery_payload_available_o`    | output    | 1 bit                     | Indicates recovery payload is available and used by Caliptra Core. Exposed as `cptra_ss_i3c_recovery_payload_available_o` to SOC |
| `recovery_image_activated_o`      | output    | 1 bit                     | Indicates an image-activation request to Caliptra Core. Exposed as `cptra_ss_i3c_recovery_image_activated_o` to SOC |
| `peripheral_reset_o`              | output    | 1 bit                     | Resets connected peripherals                                         |
| `peripheral_reset_done_i`         | input     | 1 bit                     | Acknowledges peripheral reset completion                             |
| `escalated_reset_o`               | output    | 1 bit                     | Escalated reset output                                               |
| `irq_o`                           | output    | 1 bit                     | Interrupt request                                                    |
| `disable_id_filtering_i`          | input     | 1 bit                     | Disables ID Filtering for I3C core                                   |
| `priv_ids`                        | input     | 32 bit x `NUM_PRIV_ID`    | 32 bit id list if ID filtering is enabled                            |


## I3C Integration Requirements

Hardware integration requirements for I3C are defined in [SoC Integration Requirements](#soc-integration-requirements). The following requirements must be followed by MCU firmware that controls the I3C core.

  1. Follow the programming sequence described in [Programming Sequence from AXI Side](#programming-sequence-from-axi-side) **Point#1** to initialize the I3C targets.
  2. Follow the programming sequence described in [Programming Sequence from AXI Side](#programming-sequence-from-axi-side) **Point#2** to set both I3C target device with static addresses. **Note**, this is not required if I3C Host device is using the CCC `ENTDAA` for initializing the dynamic address to both targets.

### I3C AXI USER Filtering

I3C AXI access must comply with [USB and I3C AXI Access Control](#usb-and-i3c-axi-access-control). `cptra_i3c_axi_user_id_filtering_enable_i` enables the filter. The allowlist is fixed to the MCU (`cptra_ss_strap_mcu_lsu_axi_user_i`) and Caliptra DMA (`cptra_ss_strap_caliptra_dma_axi_user_i`) identities.

## Programming Sequence

### Programming Sequence from AXI Side

1. **Initialize the Device**:

   - Write to the necessary AXI registers to configure the I3C core.
   - Ensure that the AXI interface is properly set up for communication.
   - Refer to I3C register documentation at [I3C Core Registers](https://github.com/chipsalliance/i3c-core/tree/main/src/rdl) for more details.

    ```c
    // Reference Code to Initialize the I3C core (Target Mode)
    // This code initialized I3C core for default settings.
    uint32_t i3c_reg_data;
    i3c_reg_data = 0x00000000;

    i3c_reg_data = lsu_read_32(SOC_I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_CONTROL);
    i3c_reg_data = (2 << I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_CONTROL_STBY_CR_ENABLE_INIT_LOW) | i3c_reg_data;
    i3c_reg_data = (1 << I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_CONTROL_TARGET_XACT_ENABLE_LOW) | i3c_reg_data;
    lsu_write_32(SOC_I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_CONTROL, i3c_reg_data);

    i3c_reg_data = lsu_read_32(SOC_I3CCSR_I3CBASE_HC_CONTROL);
    i3c_reg_data = (1 << I3CCSR_I3CBASE_HC_CONTROL_BUS_ENABLE_LOW) | i3c_reg_data;
    lsu_write_32(SOC_I3CCSR_I3CBASE_HC_CONTROL, i3c_reg_data);
    ```


2. **Program I3C core targets with unique static addresses**:

   - Write to the necessary AXI registers to configure the I3C core with unique static target address.
   - Ensure that the AXI interface is properly set up for communication.
   - Refer to I3C register documentation at [I3C Core Registers](https://github.com/chipsalliance/i3c-core/tree/main/src/rdl) for more details.

    ```c
    // Reference Code to Program Unique Static Address for I3C Core
    uint32_t i3c_reg_data;
    i3c_reg_data = 0x00000000;
    //setting device address to 0x5A
    i3c_reg_data = 0x00000000;
    i3c_reg_data = 90 << 0  | i3c_reg_data;
    i3c_reg_data = 1  << 15 | i3c_reg_data;
    lsu_write_32( SOC_I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_DEVICE_ADDR, i3c_reg_data);

    //setting virtual device address to 0x5B
    i3c_reg_data = 0x00000000;
    i3c_reg_data = 91 << 0  | i3c_reg_data; //0x5B
    i3c_reg_data = 1  << 15 | i3c_reg_data;
    lsu_write_32 ( SOC_I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_VIRT_DEVICE_ADDR, i3c_reg_data);
    ```

### Programming Sequence from GPIO Side

1. **Program Dynamic Address for Both Targets**:
   - Use CCC (Common Command Code) commands to assign dynamic addresses to both I3C targets.
   - Ensure that each target is programmed with a unique dynamic address.

2. **Read the Dynamic Address for Each Target**:
   - Verify the dynamic addresses assigned to each target by reading back the addresses.
   - Ensure that the addresses are correctly programmed and accessible.

## How to test : Smoke & more

  - **Basic Connectivity**
    - CCC command execution for programming Dynamic Address
    - Program & Read Recovery interface registers
    - Write and read TTI interface from each side.

  - **Recovery Sequence**
    - Test transfers the recovery image
    - Boots the device using the recovery image

  - **MCTP Test sequence**
    - MCTP Test send random 68 bytes of data and PEC to RX queue
    - MCU reads and compares the data with expected data

# USB2

## Overview

See the [USB2 hardware specification](CaliptraSSHardwareSpecification.md#caliptra-ss-usb2) for architecture and ownership. Use the subsystem [parameters](#parameters--defines) and [port table](#caliptra-subsystem-top-interface--signals) for wiring.

## Memory Map / Address map

The [Combo AXI memory map](CaliptraSSHardwareSpecification.md#combo-axi-memory-map) defines DEV0 CSR, Hub, and Recovery offsets and window sizing. DEV0 packet RAM, DEV1 CSRs, and DEV1 packet RAM use separate AXI interfaces.

## USB Integration Requirements

### USB Base Address Requirement

**The base address must be a multiple of the alignment shown below.** For example, `0x40` alignment means the lowest six address bits must be zero. Use the same base address for an interface's read and write ports.

| AXI interface prefix (both `_r_sub` and `_w_sub`) | Required base-address alignment |
|:------------------------------------------------|:--------------------------------|
| `cptra_ss_usb_combo_s_axi_if` | `0x2000` (8 KiB) for the default `USB_C_HUB_FIFO_SIZE = 196`. For other values, use the Combo window size from the [HW address map](CaliptraSSHardwareSpecification.md#combo-axi-memory-map). |
| `cptra_ss_usb_dev0_mem_s_axi_if` | `2**(USB_C_DEV0_RAM_ADDRWIDTH + 3)` bytes; default alignment `0x10000` (64 KiB). |
| `cptra_ss_usb_dev1_csr_s_axi_if` | `0x40` (64 bytes), fixed. |
| `cptra_ss_usb_dev1_mem_s_axi_if` | `2**(USB_C_DEV1_RAM_ADDRWIDTH + 3)` bytes; default alignment `0x10000` (64 KiB). |

This alignment uses the addressable window, even if the physical SRAM is
smaller. The system interconnect must decode the correct window; see
[USB Endpoint SRAM Sizing](#usb-endpoint-sram-sizing).

### USB Endpoint SRAM Sizing

Size DEV0 and DEV1 independently for their simultaneous endpoint layouts.
Each has a separate external packet SRAM containing its endpoint control list
(ECL) and data buffers. Neither SRAM includes the internal Hub descriptor store
or the Recovery image FIFO. DEV0 SRAM remains necessary for legacy EP0 and
mirrored SETUP traffic even when Recovery claims an EP0 transfer.

The [port table](#caliptra-subsystem-top-interface--signals) defines the
native interfaces. Each is a 64-bit, word-addressed SRAM interface synchronous
to `cptra_ss_clk_i`, with active-high chip select and bit mask and active-low
write enable. Provide read data for the controller's one-clock read timing;
chip select can remain asserted for an additional clock. The internal USB DMA
has priority over the corresponding memory AXI port and can delay system
access. Firmware must obey ECL buffer ownership; arbitration is not permission
to modify an active descriptor or buffer.

For native address width `W`, the addressable window is `2**W` 64-bit words,
or `2**(W + 3)` bytes. AXI uses byte addresses; the native port uses 64-bit word
addresses. The subsystem default is `W = 13`, or 8192 words / 64 KiB per
device. The standalone compound wrapper defaults to `W = 15`, or 32768 words /
256 KiB addressable per device; neither value guarantees physical SRAM exists.
The physical macro may be smaller, but every used byte must be implemented.
The wrapper truncates addresses to its window, and the memory path does not
provide an out-of-range error for a smaller macro. An access beyond the macro
can alias or have integration-dependent behavior. Decode the window correctly
and prevent software and DMA from accessing unimplemented storage.

Use this worksheet for each device:

1. List the EP0 directions and every generic endpoint direction that can be
   active at the same time for each supported configuration, combination of
   alternate settings, and speed. `USB_C_DEV0_NBPHYSEP` and
   `USB_C_DEV1_NBPHYSEP` count physical directions excluding EP0, not endpoint
   numbers: the subsystem default 28 permits EP1 through EP14 in both
   directions. The list reserves entries for both buffer slots even when a
   direction uses single buffering. The wrapper enables both single and double
   buffering for generic endpoints; EP0 has one buffer per direction.
2. Reserve an ECL at a 256-byte-aligned device-local byte offset. Its fixed
   layout occupies at most `0x100` bytes, including EP0 OUT at `0x00`, the
   SETUP descriptor at `0x04`, EP0 IN at `0x08`, reserved `0x0c`, and the
   fixed generic endpoint slots through `0xfc`. Reserving the full `0x100`
   bytes is a simple conservative choice. Separately reserve the eight-byte
   SETUP payload; do not count its descriptor twice.
3. For each enabled direction, choose one or two buffers and bound the data
   each must hold from the application's transfer size, packetization and
   ownership policy. An OUT buffer must accommodate the largest legal data
   the host can send for the advertised endpoint and the transfer that remains
   active in the buffer. An IN buffer must contain the data firmware programs
   for transmission. A USB packet limit is not a limit on a multi-packet
   application transfer. `NBytes` is 15 bits, so one descriptor cannot
   represent more than 32767 bytes.
   For each DMA service that updates a descriptor, the next offset advances by
   the number of 64-byte units touched, rounded up. When planning consecutive
   services that use the updated offset, reserve
   `64 * ceil(service_bytes / 64)` bytes for each nonempty service and sum the
   reservations; a zero-byte service consumes no data-buffer space. Bound
   `service_bytes` by the data the DMA may fetch or write, including a complete
   64-bit native word for a partial word. IN prefetch and failed or retried
   transfers must also remain within the allocation. Firmware must lay out or
   compact application data around any padding. A high-bandwidth isochronous
   service can group transactions, so do not assume one DMA service per USB
   packet. For example, three consecutive 100-byte services using the updated
   offsets require three 128-byte slots, or 384 bytes in total.
4. Put each SETUP or data buffer at a 64-byte-aligned offset and add padding
   between allocations as needed. With the subsystem's `C_DALB = 17`, the
   descriptor has an 11-bit offset in 64-byte units within the selected
   128 KiB data-buffer page. `DATABUFSTART` selects the page; buffer addresses
   concatenate the page and offset rather than adding arbitrary bases. Do not
   let a buffer or its DMA progression cross that page boundary. `EPLISTSTART`
   is independently 256-byte aligned. Keep the ECL and all buffers disjoint,
   within the implemented SRAM and within the addressable window. The
   [USB2 Programmer's Guide](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md)
   defines the entries and ownership rules.
5. Take the largest ending offset plus one across all simultaneous layouts,
   including padding and any product-specific reservations. Round up to
   64-bit words. Choose a physical depth at least that large and a supported
   `W` such that `2**W` covers it; check the page and descriptor constraints
   separately. Align and decode the AXI base to the whole addressable window.
   Larger software buffers, alternate settings, or other reservations can
   increase the required depth.

The compound device operates at full speed (FS) or high speed (HS), not low
speed. The following are allowed USB endpoint maximum packet sizes, not the
actual length of every packet or recommended buffer sizes:

| Transfer | FS maximum packet size | HS maximum packet size | USB 2.0 | Worksheet treatment |
|:---------|:---------------|:---------------|:--------|:--------------------|
| Control, EP0 OUT and IN | 8, 16, 32, or 64 bytes | 64 bytes | Section 5.5.3 | Reserve SETUP and each direction's data capacity separately. |
| Bulk, generic OUT or IN | 8, 16, 32, or 64 bytes | 512 bytes | Section 5.8.3 | Size each enabled direction and its selected buffer count. |
| Interrupt, generic OUT or IN | Up to 64 bytes | Up to 1024 bytes | Section 5.7.3 | Size for the advertised packet and software scheduling. HS high-bandwidth interrupt transactions are managed by software. |
| Isochronous, generic OUT or IN | Up to 1023 bytes | Up to 1024 bytes per transaction | Section 5.6.3 | Account for the selected alternate setting and the transactions per service interval. |

USB 2.0 section 9.6.6 also defines endpoint descriptor constraints. HS
periodic endpoints may advertise up to three transactions per microframe.
For isochronous OUT, follow the Programmer's Guide's decoded `NBytes` rule:
for high-bandwidth operation program 1024 bytes per transaction, even if the
advertised per-packet value is smaller, and reserve enough storage for that
service. The IP assumes non-final high-bandwidth isochronous transactions
are 1024 bytes. For other periodic modes, verify the implementation and
software scheduling for the advertised descriptor rather than assuming all
high-bandwidth modes are automatic.

The DMA/packet engine selects fixed upper packet limits from speed and endpoint
type; it does not read the USB descriptor's advertised maximum packet size.
Firmware must program buffer lengths and schedule transactions so that a
smaller advertised maximum is respected. Validate this for each supported
direction and alternate setting.

**Worked layouts.** These examples use device-local byte offsets, a full
`0x100`-byte ECL at zero, `DATABUFSTART = 0`, and a 64 KiB implemented SRAM
with the subsystem default `W = 13`. EP0 uses 64-byte data buffers, suitable
for HS and an FS configuration advertising 64-byte EP0 packets. These are
allocation examples, not mandatory firmware layouts. The control-only starting
offsets match the [validation firmware](../src/integration/test_suites/libs/usb/usb.h);
its programmed descriptor lengths can differ. The bulk allocations are
hypothetical, not a claim about a supplied firmware configuration. Each active
descriptor must have a DMA footprint within its allocation: at most 64 bytes
for these EP0 data buffers or 512 bytes for each bulk buffer. Split larger
transfers across rearmed buffers or allocate more space.

| Allocation | Control only | Control plus HS bulk EP1 OUT and IN, double buffered |
|:-----------|:-------------|:----------------------------------------------------|
| ECL, including SETUP descriptor and reserved slots | `0x000-0x0ff` | `0x000-0x0ff` |
| SETUP payload, then alignment padding | `0x100-0x107`, `0x108-0x13f` | Same |
| EP0 OUT / IN, 64 bytes each | `0x140-0x17f` / `0x180-0x1bf` | Same |
| EP1 OUT buffers 0 / 1, 512 bytes each | Not allocated | `0x1c0-0x3bf` / `0x3c0-0x5bf` |
| EP1 IN buffers 0 / 1, 512 bytes each | Not allocated | `0x5c0-0x7bf` / `0x7c0-0x9bf` |
| Last occupied byte; footprint; 64-bit words | `0x1bf`; 448 bytes; 56 words | `0x9bf`; 2496 bytes; 312 words |
| Remaining in 64 KiB physical SRAM | 65088 bytes (`0xfe40`) | 63040 bytes (`0xf640`) |

For the second layout, single-buffered bulk OUT and IN require two 512-byte
buffers instead of four: place them at `0x1c0-0x3bf` and `0x3c0-0x5bf`.
The last byte is `0x5bf`, the footprint is 1472 bytes / 184 words, and
64064 bytes (`0xfa40`) remain. All examples stay within the first 128 KiB
data page. For `W = 13`, the AXI memory base must be aligned to `0x10000`,
regardless of the smaller used footprint.

### AXI Access Restrictions

Firmware and SoC agents must issue only aligned 32-bit DWORD accesses on all four USB AXI interfaces, as required by the [hardware access restrictions](CaliptraSSHardwareSpecification.md#dword-only-accesses):

- Use 4-byte-aligned addresses and `ARSIZE`/`AWSIZE = 3'b010` (4 bytes per beat).
- Supply a complete DWORD and `WSTRB = 4'b1111` on every write beat.

A misaligned address or wrong `AxSIZE` causes USB to reject the burst with `SLVERR`, without touching the target. Reads return zero data on every beat; writes must still send all data beats before receiving their single error response.

USB neither checks nor honors `WSTRB`. A write with partial or zero strobes is not rejected; it writes the entire DWORD.

### AXI USER Filtering

USB AXI access must comply with [USB and I3C AXI Access Control](#usb-and-i3c-axi-access-control). Policy groups and filter behavior are defined in the hardware specification's [Ownership and access](CaliptraSSHardwareSpecification.md#ownership-and-access) and [AXI USER filtering](CaliptraSSHardwareSpecification.md#axi-user-filtering) sections.

| Policy | Filter enable | Allowlist | Authorized identities |
|:-------|:--------------|:----------|:----------------------|
| Combo | `cptra_ss_usb_combo_enable_axi_user_filtering_i` | `cptra_ss_usb_combo_priv_axi_users_i` | `cptra_ss_strap_mcu_lsu_axi_user_i` and `cptra_ss_strap_caliptra_dma_axi_user_i` |
| DEV1 | `cptra_ss_usb_dev1_enable_axi_user_filtering_i` | `cptra_ss_usb_dev1_priv_axi_users_i` | Designated SoC firmware owner, plus `cptra_ss_strap_mcu_lsu_axi_user_i` only if MCU needs DEV1 access |

Fill every allowlist slot with an authorized identity, repeating an entry for spare slots rather than leaving them zero.

### USB PHY Mode Selection

Both UTMI and ULPI are supported. The Hub register field `PHY_MODE` selects the active PHY (`0` = UTMI, `1` = ULPI). `PHY_MODE` is a static configuration. MCU firmware must program it once after reset, before it sets `HUB_DCON`, and must not change it after that.

### USB Scan Mode

When `cptra_ss_cptra_core_scan_mode_i` is high, USB:

- uses `cptra_ss_rst_b_o` directly as the PIE reset instead of the internally synchronized reset;
- disables selected asynchronous clock-control paths;
- selects the PIE clock with `cptra_ss_usb_scan_pie_clk_sel_i` (`0` = `cptra_ss_usb_utmi_clk_i`, `1` = `cptra_ss_usb_ulpi_clk_i`) instead of the Hub `PHY_MODE` field.

Drive `cptra_ss_usb_scan_pie_clk_sel_i` to select the PHY clock input that carries the scan clock. It has no effect while scan mode is low.

### USB DEV0 Enable and Connect

MCU firmware must follow these rules for DEV0 `DCON` and `DEV_EN`:

1. MCU firmware must set DEV0 `DCON` and `DEV_EN` together and clear them together, in the same register write. DEV0 must never have `DCON = 1` while `DEV_EN = 0`.
2. Cold boot ([MCU FW Boot Update](#mcu-fw-boot-update)): MCU runtime firmware may disconnect DEV0 and connect it again, to present descriptors with capabilities that MCU ROM does not have.

   a. MCU is brought up before DEV1 FW, and it shall do this update before DEV1 FW is running.  
3. Warm reset ([MCU Warm Reset FW Update](#mcu-warm-reset-fw-update)): the USB reset (`cptra_ss_rst_b_o`) clears `HUB_DCON`, DEV0 `DCON`, and DEV1 `DCON`. MCU firmware must initialize and connect the hub and DEV0 again.
4. Hitless update ([MCU Hitless FW Update](#mcu-hitless-fw-update)) or any other MCU-only reset: MCU firmware must not disconnect DEV0. New DEV0 descriptors are allowed only through a hub port 1 reset, as specified in [USB2 Programmer's Guide section 7.1](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#71-device-0-attachment-and-address-continuity).

### USB Recovery Bring-up and Error Handling

The [hardware flow](CaliptraSSHardwareSpecification.md#usb-streaming-boot)
defines the actor responsibilities. The
[USB2 Programmer's Guide](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#ocp-recovery-programming)
owns the controller and Recovery programming procedures; the
[USB Recovery architecture](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#dev0-ocp-recovery)
describes the internal mechanisms and documented deviations. Apply the
following system obligations:

- Supply the clocks, PHY connections, and resets in the existing
  [clock](#clock), [reset](#reset), and port requirements. The USB PHY clock
  is separate from the subsystem clock; provide the selected 60 MHz PHY clock
  and meet the subsystem clock minimum. Program the static PHY mode before
  connecting. USB Recovery logic and its register/FIFO path use the subsystem
  clock and reset; USB bus reset or DEV0 local reset/disconnect also clears
  Recovery-local transaction state and FIFO contents.
- Configure the selected transport and its correct Recovery base strap before
  Caliptra latches the straps. For ordinary USB recovery, connect
  `cptra_ss_usb_recovery_payload_available_o` to
  `cptra_ss_usb_recovery_payload_available_i`, and
  `cptra_ss_usb_recovery_image_activated_o` to
  `cptra_ss_usb_recovery_image_activated_i`. These paths are distinct from
  DEV0 endpoint interrupt delivery to MCU. Preserve the access isolation and
  DWORD-only rules above.
- MCU firmware must install the Recovery interface and functional descriptors,
  initialize the DEV0, ECL, EP0, and hub (if hub mode is used) and establish valid identity,
  capability, and initial status policy before connection. It must service
  reset and standard enumeration; the host must configure DEV0 before using
  Recovery. Caliptra firmware must publish the appropriate Recovery status,
  heartbeat if advertised, and final identity/capability values when it takes
  ownership. Do not treat hardware reset defaults as product policy.
- Configure advertised features to match implemented platform behavior.
  The current validation firmware clears Forced Recovery, Management Reset,
  Device Reset, Interface Isolation, and Flashless Boot, and enables identity
  and vendor support after initializing their data. With the current register
  defaults this produces `AGENT_CAPS = 0x1691`. This is a validation profile,
  not a production requirement. Its Push C-image capability lacks the
  `INDIRECT_CTRL` dependency required by OCP Recovery v1.1 section 9.2:
  direct CMS memory access is not implemented. Validation reports that
  specific finding as a warning, not a conformance pass. Product owners must
  resolve the mismatch for their claimed compliance profile. With the five
  reset-related capabilities clear, `DEVICE_RESET` is unsupported; command
  admission follows the live capability fields if policy changes.
- MCU firmware must qualify legacy EP0 work by notification, handle
  replacement SETUPs, and meet the host response timing. Follow the
  [legacy SETUP service procedure](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#mcu-service-only-notified-legacy-setup-requests),
  including its descriptor ownership, staged-address, and concurrency rules.
- The Recovery Agent must discover the live transfer limits and capabilities,
  respect FIFO readiness, and retry flow-controlled transfers. Caliptra must
  drain each published batch completely. Follow the
  [host transfer](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#recovery-agent-discover-and-transfer)
  and [Caliptra drain](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#caliptra-firmware-drain-and-process-the-image)
  procedures and the implementation-specific
  [USB-OCP-FIFO-001](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#usb-ocp-fifo-001)
  and [USB-PING-001](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#usb-ping-001)
  deviations rather than assuming general OCP or USB behavior.
- After processing a USB activation request, Caliptra firmware must write
  `0x0F` to the activation byte via DMA, preserving the CMS and image selection.
  This is a W1C acknowledgment, not a host write: a firmware write of zero
  leaves the request pending. The Recovery Agent must keep the selection
  unchanged and wait until the 0xF value in `ACTIVATE_REC_IMG` has been cleared before
  submitting another activation, even for the same CMS and image selection.
- The same EXT W1C semantics apply to `DEVICE_RESET.RESET_CTRL`; admission
  of the USB command is a separate capability check. Firmware must preserve
  `FORCED_RECOVERY` and `IF_CTRL` in the acknowledgment DWORD. After an
  accepted nonzero reset request, the Recovery Agent must keep those fields
  unchanged and wait until `RESET_CTRL` reads zero before issuing another
  `DEVICE_RESET` write, even for the same reset code.
- Firmware must reconcile abort history and image progress after interrupted
  transfers, report failure or restart as appropriate, and never treat an
  incomplete image as complete. Confirm general-error publication and retry
  when appropriate; a completed register write or self-clearing request is
  not confirmation. Account for prior errors and concurrent host status
  reads. After reconnect, the host must issue a USB bus reset before new
  endpoint traffic. Follow the
  [error, abort, and reset procedures](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#errors-aborts-and-reset).

# CDC analysis and constraints

Clock Domain Crossing (CDC) analysis is performed on Caliptra Subsystem. The following are the results and recommended constraints for integrators using standard CDC analysis EDA tools.

In an unconstrained environment, several CDC violations are anticipated. CDC analysis requires the addition of constraints to identify valid synchronization mechanisms and/or static/pseudo-static signals.

### Known Issues
 Will not affect complete solution.
  - Suppressible error in [Line 235](https://github.com/chipsalliance/caliptra-rtl/blob/ea416cbe89805221a0cdb92a34a2cfefb795fbec/src/entropy_src/rtl/entropy_src.sv#L235) of entropy_src.sv
    - Occurs in stub code. Comment out to proceed
  - Function definition in [Line 45](https://github.com/chipsalliance/caliptra-rtl/blob/ea416cbe89805221a0cdb92a34a2cfefb795fbec/src/caliptra_prim/rtl/caliptra_prim_sparse_fsm_flop.sv#L45) of caliptra_prim_sparse_fsm_flop.sv may cause CDC tool to quit compilation
    - CALIPTRA_INC_ASSERT not defined by default
    - Comment out code under if condition for CDC analysis

## Analysis of missing synchronizers
* All of the signals, whether single-bit or multi-bit, originate from the CaliptraClockDomain clock and their endpoint is the RISCV JTAG clock domain in both Caliptra Core and MCU.
* The violations occur on the read path to the JTAG.
* We only need to synchronize the controlling signal for this interface.
* Inside the dmi\_wrapper, the dmi\_reg\_en and dmi\_reg\_rd\_en comes from dmi\_jtag\_to\_core\_sync, which is a 2FF synchronizer.

The following code snippets and schematic diagrams illustrate the CDC violations that end at the JTAG interface.

*Figure: Code snippet showing JTAG-originating CDC violations*

el2_dbg.sv
```verilog
rvdffe #(32) dmi_rddata_reg (.din(dmi_reg_rdata_din[31:0]), .dout(dmi_reg_rdata[31:0]), .en(dmi_reg_en), .rst_l(dbg_dm_rst_l), .clk(clk), .*);
```

soc_ifc_top.sv
```verilog
cptra_uncore_dmi_reg_rdata <= cptra_uncore_dmi_unlocked_reg_en ? cptra_uncore_dmi_unlocked_reg_rdata_in : 
                              cptra_uncore_dmi_locked_reg_en   ? cptra_uncore_dmi_locked_reg_rdata_in : cptra_uncore_dmi_reg_rdata;
```

dmi_mux.v
```verilog
// Read mux
assign dmi_rdata = is_uncore_aperture ? dmi_uncore_rdata : dmi_core_rdata;
```

*Figure: Schematic diagram showing JTAG-originating CDC violations*

![](./images/caliptra_ss_cdc_violation_path1.png)

![](./images/caliptra_ss_cdc_violation_path2.png)

![](./images/caliptra_ss_cdc_violation_path3.png)

![](./images/caliptra_ss_cdc_violation_path4.png)

## CDC analysis conclusions
* Missing synchronizers appear to be the result of “inferred” and/or only 2-FF instantiated synchronizers.
    * dmi\_jtag\_to\_core\_sync.v contains inferred 2FF synchronizers on the control signals “dmi\_reg\_wr\_en” and “dmi\_reg\_rd\_en”.
    * 2FF synchronizer inferences are considered non-compliant and should be replaced by an explicitly instantiated synchronization module, which is intended to be substituted on a per-integrator basis.
        * cdc report scheme two\_dff -severity violation
* Multi-bit signals are effectively pseudo-static and are qualified by synchronized control qualifiers.
    * Pseudo-static: wr\_data, wr\_addr
        * cdc signal reg\_wr\_data  -module dmi\_wrapper -stable
        * cdc signal reg\_wr\_addr  -module dmi\_wrapper -stable
* The core clock frequency must be at least twice the TCK clock frequency of each TAP EPs for the JTAG data to pass correctly through the synchronizers.

## CDC constraints
* cdc report scheme two\_dff -severity violation
* cdc signal reg\_wr\_data  -module dmi\_wrapper -stable
* cdc signal reg\_wr\_addr  -module dmi\_wrapper -stable
* cdc signal rd\_data       -module dmi\_wrapper -stable
* cdc signal reg\_wr\_data  -module css\_mcu0\_dmi\_wrapper -stable
* cdc signal reg\_wr\_addr  -module css\_mcu0\_dmi\_wrapper -stable
* cdc signal rd\_data       -module css\_mcu0\_dmi\_wrapper -stable
* cdc signal jtag\_dmi\_req_i -module dmi\_cdc -stable
* cdc signal jtag\_dmi\_resp_o -module dmi\_cdc -stable
* cdc signal core\_dmi\_req_o -module dmi\_cdc -stable
* cdc signal core\_dmi\_resp_i -module dmi\_cdc -stable


# Reset Domain Crossing

## Reset Architecture

The below diagram illustrates the internal reset architecture of Caliptra SS.

![](images/Reset_Architecture.png)

The reset block diagram below illustrates the RTL implementation of various resets.

![](images/Reset_Block_Diagram.png)

The below diagram illustrates how various internal blocks are connected to either primary resets or internally generated resets.

![](images/Reset_Connection.png)

Similar to Caliptra Core, we solve the problem of RDC using gated clocks which are gated during reset assertion. Below diagram illustrates the clock connections of various sub-modules.

![](images/Clock_Connection.png)

## Reset Domain Stamping and Constraints

RDC analysis was run with Real Intent Meridian RDC 2022.A.P10.2. All signal paths in this section and in [RDC Waivers](#rdc-waivers) are relative to `caliptra_ss_top`; rebase them to the actual Subsystem instance in an integrated design. Bit numbers and generated instance numbers are significant. An asterisk stands for varying implementation names, descendants, or members of a register array.

The analysis makes the following functional assumptions:

- Scan is disabled: `cptra_ss_cptra_core_scan_mode_i` and `scan_mode` are low.
- The debug modules of the three RISC-V cores are inactive: `caliptra_top_dut.rvtop.veer.dbg.dmcontrol_reg[0]` (Caliptra Core main core), `caliptra_top_dut.rvtop.lockstep.xshadow_core.dbg.dmcontrol_reg[0]` (Caliptra Core lockstep shadow core) and `rvtop_wrapper.rvtop.veer.dbg.dmcontrol_reg[0]` (MCU) are low. Bit 0 is `dmactive`; holding it low keeps the debug-module logic in reset. This excludes active-debug flows, not just core-reset requests (`ndmreset`, bit 1). Revisit this assumption if a debugger can activate a module during the reset cases being reviewed.
- The I3C recovery bypass is disabled, so streaming boot goes through the I3C core: `i3c.i3c.xrecovery_handler.bypass_i3c_core_i` is low.
- `cptra_ss_rst_b_o` resets the UTMI clock-OK flops (`utmi_clk_not_ok_s`, `utmi_clk_not_ok_ss`). With scan mode low, a low `cptra_ss_usb_utmi_clk_lock_i` or a low internal `clock_on` also sets them asynchronously. `cptra_ss_usb_utmi_clk_lock_i` is therefore an asynchronous reset source, not ordinary data. `third_party/usb2/tools/rdc/usb_common.sdc` declares it as an asynchronous reset.
- The USB PHY mode is fixed per run: `usb_core_i.u_hub_compound.phy_mode` is low for UTMI runs and high for ULPI runs. Both runs are required.
- No user-defined synchronizer cell is declared. Paths ending in the first stage of the two-stage synchronizers (`caliptra_prim_flop_2sync`) are handled by a waiver, not by synchronizer recognition.

The analysis also relies on these integration requirements:

- Release of `cptra_ss_pwrgood_i`, `cptra_ss_rst_b_i`, `cptra_ss_mci_cptra_rst_b_i` and `cptra_ss_mcu_rst_b_i` must be synchronized to `cptra_ss_clk_i`. Release of the JTAG resets (`cptra_ss_cptra_core_jtag_trst_n_i`, `cptra_ss_mcu_jtag_trst_n_i`, `cptra_ss_lc_ctrl_jtag_i_trst_n`) must be synchronized to the corresponding JTAG clock. Reset assertion may be asynchronous.
- `cptra_ss_lc_ctrl_scan_rst_ni_i` is used only in scan mode. In scan mode the LC controller switches its DMI/TAP clock from the JTAG clock to `cptra_ss_clk_i`, and the DMI CDC block applies this reset directly to `cptra_ss_clk_i`-domain storage. Its release must therefore be synchronized to `cptra_ss_clk_i`, not to the JTAG clock.
- `cptra_ss_mci_cptra_rst_b_o` is connected to `cptra_ss_mci_cptra_rst_b_i` without additional sequencing.

The Below table illustrates various reset domains that we have in the design. We assume that all resets are asserted at timestamp 5, and the constrained signal is held high or low around that time (for instance, from timestamp 2 to timestamp 8). A constraint is local to that reset case; it is not a requirement to hold that value throughout normal operation. Internally generated resets are declared as functional resets.

| Reset Group | Description | HW Reset Signal | Constraints | False path groups |
|-|-|-|-|-|
| CPTRA_SS_PWRGD | Primary reset input corresponding to SOC Powergood |  cptra_ss_pwrgood_i || CPTRA_SS_PWRGD -> all |
| CPTRA_SS_PRIM_RST | Primary reset input corresponding to SOC Warm Reset | cptra_ss_rst_b_i | caliptra_top_dut.soc_ifc_top1.soc_ifc_reg_hwif_out.CPTRA_FUSE_WR_DONE.done.value -> HIGH <br> i3c.i3c.xrecovery_handler.xrecovery_executor.image_activated_o -> LOW <br> i3c.i3c.xrecovery_handler.xrecovery_executor.payload_available_q  -> LOW | CPTRA_SS_PRIM_RST -> CPTRA_CORE_UC_RST <br> CPTRA_SS_PRIM_RST -> CPTRA_CORE_NON_CORE_RST <br> CPTRA_SS_PRIM_RST -> CPTRA_SS_RST <br> CPTRA_SS_PRIM_RST -> CPTRA_SS_MCU_RST <br> CPTRA_SS_PRIM_RST -> CPTRA_DMI_NON_CORE_RST |
| CPTRA_SS_RST | Caliptra SS MCI Boot Sequencer generated reset used by various other SS level logic blocks and Caliptra Core | cptra_ss_mci_cptra_rst_b_i <br> mci_top_i.i_boot_seqr.cptra_ss_rst_b_o <br> Asynchronous set of usb_core_i.u_hub_compound clock_on and clk_off_counter | mci_top_i.i_boot_seqr.rdc_clk_dis -> HIGH <br> mci_top_i.i_boot_seqr.early_warm_reset_warn -> HIGH <br> mci_top_i.i_boot_seqr.boot_fsm[11:0] -> 12'b1000_1100_1101 (BOOT_IDLE) <br> i3c.i3c.xrecovery_handler.xrecovery_executor.image_activated_o -> LOW <br> i3c.i3c.xrecovery_handler.xrecovery_executor.payload_available_q -> LOW <br> caliptra_top_dut.soc_ifc_top1.soc_ifc_reg_hwif_out.CPTRA_FUSE_WR_DONE.done.value -> HIGH | CPTRA_SS_RST -> CPTRA_SS_PRIM_RST <br> CPTRA_SS_RST -> CPTRA_CORE_NON_CORE_RST <br> CPTRA_SS_RST -> CPTRA_CORE_UC_RST <br> CPTRA_SS_RST -> CPTRA_SS_MCU_RST <br> CPTRA_SS_RST -> CPTRA_DMI_NON_CORE_RST |
| CPTRA_CORE_NON_CORE_RST | Caliptra Core Boot FSM generated reset used by various other Caliptra Core logics | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_boot_fsm.cptra_noncore_rst_b | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_boot_fsm.rdc_clk_dis -> HIGH <br> caliptra_top_dut.soc_ifc_top1.i_soc_ifc_boot_fsm.arc_IDLE -> HIGH <br> mci_top_i.i_boot_seqr.rdc_clk_dis -> HIGH | CPTRA_CORE_NON_CORE_RST -> CPTRA_SS_RST <br> CPTRA_CORE_NON_CORE_RST -> CPTRA_SS_PRIM_RST <br> CPTRA_CORE_NON_CORE_RST -> CPTRA_CORE_UC_RST <br> CPTRA_CORE_NON_CORE_RST -> CPTRA_SS_MCU_RST |
| CPTRA_CORE_UC_RST | Caliptra Core Boot FSM generated microcontroller reset for Caliptra Core RISCV | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_boot_fsm.cptra_uc_rst_b | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_boot_fsm.fw_update_rst_window -> HIGH <br> caliptra_top_dut.aes_inst.aes_inst.u_aes_core.u_aes_control.gen_fsm[0].gen_fsm_p.u_aes_control_fsm_i.u_aes_control_fsm.aes_ctrl_cs[5:0] -> 6'b001001 <br> caliptra_top_dut.sha3.hsel_i -> LOW <br> caliptra_top_dut.aes_inst.aes_cif_req_dv -> LOW | |
| CPTRA_SS_MCU_RST | Caliptra SS MCI Boot Sequencer generated microcontroller reset for Caliptra SS RISCV | cptra_ss_mcu_rst_b_i <br> mci_top_i.i_boot_seqr.mcu_rst_b | mci_top_i.i_boot_seqr.fw_update_rst_window -> HIGH <br> mci_top_i.i_mci_mcu_trace_buffer.mcu_trace_rv_i_valid_ip -> LOW | |
| CPTRA_DMI_NON_CORE_RST | Active-high reset generated by the LC controller DMI-over-JTAG block | u_lc_ctrl.u_dmi_jtag.dmi_clear | | CPTRA_DMI_NON_CORE_RST -> all |
| JTAG_RST | External JTAG resets | cptra_ss_cptra_core_jtag_trst_n_i <br> cptra_ss_mcu_jtag_trst_n_i <br> cptra_ss_lc_ctrl_jtag_i_trst_n <br> cptra_ss_lc_ctrl_scan_rst_ni_i | | JTAG_RST -> all |

Notes on the reset groups:

- CPTRA_SS_RST: the MCI boot sequencer drops `cptra_ss_rst_b_o` and `cptra_ss_mci_cptra_rst_b_o` on the same clock edge, so both resets are treated as one case. The boot sequencer forces `BOOT_IDLE` one clock before it drops `cptra_ss_rst_b_o`, so requests that are only used in later states (for example `RESET_REQUEST.mcu_req`, used only in `BOOT_WAIT_MCU_RST_REQ`) cannot reach the state machine. `boot_fsm` uses the sparse 12-bit encoding defined in `mci_pkg.sv`; update this constraint if that encoding changes. An earlier constraint that described the old 4-bit encoding (`boot_fsm[3:0]` low) matched the low nibble of `BOOT_WAIT_MCU_RST_REQ` after the encoding changed, and produced false findings.
- CPTRA_SS_RST: the asynchronous set of `clock_on` and `clk_off_counter` in `usb_core_i.u_hub_compound` (`clk_off_counter_proc` in the VHDL) is treated as an active-low functional reset in this case. It asserts with `cptra_ss_rst_b_o` through the two-stage synchronized `sync_ss_reset_n`, and on USB wake-up events (`set_clock_on`).
- CPTRA_SS_MCU_RST: the trace-valid constraint reflects the MCI boot sequencer resetting the MCU only after it is halted.
- CPTRA_CORE_UC_RST: the register-interface requests of the other Core blocks (DOE, ECC, HMAC, key vault, PCR vault, data vault, SHA512, SHA256, CSRNG, entropy source, the SoC interface AHB slave and the AES AHB/CLP register interfaces) are not constrained. Findings that such conditions would remove are reported and must be reviewed.
- CPTRA_CORE_NON_CORE_RST: the Core AXI outstanding-transaction counter (`caliptra_top_dut.s_axi_active[2:0]`) is not constrained; the corresponding finding is waived instead.
- The path from the Core LSU to the entropy-source packer has no waiver. If it is reported, it is safe only when the firmware FIFO write pulse is low around the reset; confirm that condition before waiving it.

The false path groups rely on the following design reasoning. A direction means that logic affected by the source reset feeds logic associated with the destination reset; an exception in one direction does not imply one in the reverse direction. Directions not listed (for example from CPTRA_SS_MCU_RST or from CPTRA_CORE_UC_RST) are analyzed.

- Power-good reset is intended to cover the reset domains beneath it.
- The Subsystem primary reset is turned by the MCI boot sequencer into the Subsystem warm reset, the MCU reset and the Caliptra Core warm reset, so the domains it feeds are themselves reset in the same sequence.
- The Subsystem warm reset and the Caliptra Core warm reset are asserted on the same edge. The Core warm reset resets the Core boot state machine, which generates the Core microcontroller and non-core resets; the MCU is reset as part of the same sequence.
- A Core non-core reset is assumed to occur only together with a Subsystem warm reset.
- The JTAG and LC controller DMI exclusions have no destination limit and rely on these resets being debug-only. Review them for the actual debug and manufacturing flows.

These are assumptions behind the exclusions, not proof that every integration satisfies them. Confirm them if reset generation or ordering changes.

**The current analysis only focuses on RDC crossing which are internal to Caliptra SS. Any RDC crossings with external flops need to be handled by integrators.** Integration-level reset generation, memory implementation (including the USB packet SRAMs and their clocks), and test and fuse-programming resets need their own review outside `caliptra_ss_top`.

## Reset Sequencing

The below waveform illustrates how various resets of Caliptra SS and Caliptra Core are sequenced in the design.

![](images/Reset_sequencing.png)

The red and blue line indicates that the input Caliptra SS warm reset (cptra_ss_rst_b_i) needs to be asserted for at least 32 clock cycles for the reset assertion to propagate through various levels of hierarchy.

## RDC Waivers

The Subsystem analysis uses the waivers below. Each waiver is restricted to the listed rule, and to the listed reset case where one is given. The Caliptra Core LSU to entropy-source packer waiver is not part of this set (see [Reset Domain Stamping and Constraints](#reset-domain-stamping-and-constraints)). Use the waivers as conditional exceptions; do not extend a waiver to unrelated paths that happen to be reported together with an accepted path.

| Waiver | Rule | Source | Destination | Justification |
|-|-|-|-|-|
| cpu_halt_status_to_icg | Reset-domain crossing metastability | caliptra_top_dut.rvtop.veer.dec.tlu.exthaltff.genblock.dff.dout[7] | Enable latch of caliptra_top_dut.cg.user_icg.* <br> Enable latch of caliptra_top_dut.cg.user_soc_ifc_icg.* <br> (with generic clock gates: cg.caliptra_icg.en_lat and cg.caliptra_soc_ifc_icg.en_lat) | Firmware-update reset is initiated by the microcontroller itself. A halted microcontroller cannot initiate that reset, so the halt-status indication already has its reset value when that reset occurs. Accepted by the Caliptra team. The waiver covers only this halt-status path into the named clock-gate storage. |
| no_axi_bus_active | Reset-domain crossing metastability | caliptra_top_dut.s_axi_active[2:0] | Enable latch of caliptra_top_dut.cg.user_soc_ifc_icg.* | No AXI transaction is outstanding into the Caliptra Core when warm reset is asserted, so the counter does not change because of the reset. Integrations must guarantee that no transaction is outstanding before warm reset. |
| streaming_boot_select_to_axi_dma | Reset metastability | mci_top_i.i_mci_reg_top.i_mci_reg.field_storage.HW_CAPABILITIES.STREAMING_BOOT_SELECT.value* | caliptra_top_dut.soc_ifc_top1.i_axi_dma.i_axi_dma_ctrl.rd_req_count_for_payload* <br> caliptra_top_dut.soc_ifc_top1.i_axi_dma.i_axi_dma_ctrl.rd_req_stall | `STREAMING_BOOT_SELECT` selects between the I3C and USB payload-available signals sampled by the DMA read-request logic. It is configured and locked by the MCU after cold boot and is static while the DMA is active. Any warm reset that clears it also triggers a Caliptra Core warm reset, which gates the DMA clock (`rdc_clk_cg`); when the DMA is idle, both destinations are forced. |
| mcu_rst_to_mci_trace_buffer | Reset metastability (CPTRA_SS_MCU_RST only) | rvtop_wrapper.rvtop.veer.* | mci_top_i.i_mci_mcu_trace_buffer.* | The MCI boot sequencer asserts MCU reset only after the MCU is halted. A halted MCU keeps trace valid low, which blocks all writes into the trace buffer. Accepted by the Caliptra team. |
| cptra_core_uc_rst_to_mci_trace_buffer | Reset metastability (CPTRA_CORE_UC_RST only) | caliptra_top_dut.rvtop.* | mci_top_i.i_mci_mcu_trace_buffer.* | Known limitation, not a false finding: the Core trace (main or lockstep shadow core) can be routed into the MCI trace buffer, and a Core reset while its trace is being captured can corrupt one trace-buffer entry. The Caliptra team accepts this single-entry corruption to avoid hardware complexity. |
| lockstep_shadow_rst_combo | Reset driven through combinational logic | caliptra_top_dut.rvtop.lockstep.delayed_input.rst_shadow_sr* <br> caliptra_top_dut.rvtop.lockstep.delayed_input.rst_dbg_shadow_sr* | All shadow-core storage reset by `rst_shadow` or `rst_dbg_shadow` | The shadow-core resets are the AND of a lockstep-delay shift register, which is cleared asynchronously by the main-core reset and fills with ones on the core clock. On assertion all bits clear together, so the AND falls once. On release the bits rise one per clock, so the AND rises once, synchronously, LOCKSTEP_DELAY cycles after the main core. In scan mode the reset multiplexer passes the main-core reset directly. The reset is therefore glitch-free by construction. |
| path_ending_at_2ff_sync | Reset metastability | Any | \*.u_sync_1.gen_generic.u_impl_generic.\* (first stage of `caliptra_prim_flop_2sync`) <br> \*.i_rst_window_sync.\* (reset-window synchronizers of the boot state machines) | These flops are the metastability-capturing stage of a two-stage synchronizer by design. The waiver does not cover problems on the synchronizer clock, on resets inside the synchronizer, or in logic that uses the synchronized value before it is stable. Recheck the matched instances if synchronizer implementations change. |
| otp_broadcast_ss_rst_caliptra_core | Reset metastability | u_otp_ctrl.otp_broadcast_o.secret_prod_partition_0_data.* <br> u_otp_ctrl.otp_broadcast_o.valid* | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_reg.field_storage.fuse_field_entropy* <br> caliptra_top_dut.soc_ifc_top1.i_soc_ifc_reg.field_storage.fuse_uds_seed* | The Caliptra fuse registers load only before fuse writing completes, and the warm reset cases assume `CPTRA_FUSE_WR_DONE` is high. This basis is to be confirmed with the Caliptra and OTP owners. |
| usb_packet_sram_reset_integration | Reset metastability <br> Reset-domain crossing metastability | usb_core_i.u_hub_compound.* (reset by `usb_axi_aresetn`, which is `cptra_ss_rst_b_o`) | The two USB packet SRAMs connected to the hub's `dev0_mem_*` and `dev1_mem_*` interfaces (outside `caliptra_ss_top`; match them to the integration's memory instances) | Confirmed by the USB IP owner: the SoC must gate both SRAM clocks before and during the USB reset, or contain reset-time accesses and fully clear or reinitialize both SRAMs before normal use. If an integration meets neither condition, this waiver does not apply. |
| usb_hub_rst_synchronizer | Flops reset from an asynchronous clock domain | `cptra_ss_rst_b_o` (the hub's `hresetn`, on the `cptra_ss_clk_i` domain) | usb_core_i.u_hub_compound: `sync_s_reset_n`, `sync_ss_reset_n` (two-flop `hresetn` synchronizer on the PHY clock `pie_clk`: the UTMI clock in UTMI runs, the ULPI clock in ULPI runs) <br> `utmi_clk_not_ok_s`, `utmi_clk_not_ok_ss` (UTMI clock) | Confirmed by the USB IP owner: these are the intended reset synchronizers. They assert asynchronously and release synchronously. |
| usb_hub_clock_on_async_set | Flops reset from an asynchronous clock domain <br> Reset driven through combinational logic | Asynchronous set of `clock_on` and `clk_off_counter`, active when `sync_ss_reset_n` is low, or when the USB wake-up `set_clock_on` is high and `scan_mode` is low | usb_core_i.u_hub_compound: `clock_on`, `clk_off_counter` | Confirmed by the USB IP owner: this is the intended asynchronous wake-up path, its release is safe relative to `pie_clk`, and `scan_mode` low is the intended functional setting. |
| dcls_disable_to_dcls_en | Reset metastability <br> Reset-domain crossing metastability | mci_top_i.i_mci_reg_top.i_mci_reg.field_storage.HW_CAPABILITIES.CPTRA_CORE_DCLS_CORRUPTION_DETECTION_DISABLE.value (reset by CPTRA_SS_PRIM_RST and CPTRA_SS_RST) | caliptra_top_dut.soc_ifc_top1.i_soc_ifc_reg.field_storage.CPTRA_HW_CONFIG.DCLS_en.value (reset by CPTRA_CORE_NON_CORE_RST) | `DCLS_en` captures `dcls_en` only while `strap_we` is high, in the first cycle after the Core non-core reset releases, and holds its value otherwise. When the Subsystem reset asserts, the MCI register resets immediately; the Core reset comes from the MCI boot sequencer and asserts a few cycles later. In that window `strap_we` is low and `DCLS_en` holds its value. Once the Core reset asserts, `DCLS_en` is itself held in reset, and after release it samples the MCI register once, while that register is stable. The path is still reported because `strap_we` is reset by the Core non-core reset, which is in a different reset group. Limited to this register pair; other straps captured with `strap_we` are still analyzed. |
| cptra_core_uc_rst_lsu_to_aes_key_init | Reset metastability (CPTRA_CORE_UC_RST only) | caliptra_top_dut.rvtop.veer.Gen_AXI_To_AHB.lsu_axi4_to_ahb.buf_dataff.* (reset by CPTRA_CORE_UC_RST) | caliptra_top_dut.aes_inst.aes_inst.u_aes_core.key_init_q (reset by CPTRA_CORE_NON_CORE_RST) | LSU write data reaches `key_init_q` only through the AES software key registers, which need a register write. In a firmware-update reset the Core boot state machine raises `fw_update_rst_window` two cycles before `cptra_uc_rst_b` asserts and keeps it high while the wait counter runs. The window drives `force_bus_idle` on the Core AHB bus, so no access to AES can be in progress when the reset asserts. The microcontroller reset asserts without the window only when the boot state machine enters `BOOT_ERROR`, which happens only on an invalid state encoding; `BOOT_ERROR` is terminal and raises the fatal error `CPTRA_HW_ERROR_FATAL.fsm_error`, so metastability is not a concern there. The Caliptra Core assertion `ERR_UC_RST_ASSERT_NO_WINDOW` makes the same exception. The path is still reported because the analysis cannot correlate the AES sideload write enable with the key-initialization mux select: when sideload is enabled the mux selects key-manager data, not bus data. Agreed with the Caliptra team. |

# Synthesis

Synthesis has been performed at CALIPTRA_SS_WRAPPER level which encompasses the following :-

- *caliptra_ss_top*
- Memories instantiated outside using tech specific macros

Design converges at 400MHz 0.72V using an industry standard, advanced technology node as of 2026 December.

## Netlist synthesis data

The following table illustrates representative netlist synthesis results using industry standard EDA synthesis tools and tool configurations.

These metrics are inclusive of *caliptra_ss_top*: Caliptra Core, MCU (VeeR core), MCI, I3C, USB, Fuse Controller, Life Cycle Controller and the AXI/TL-UL interconnect. Memory Area covers the memory macros instantiated in CALIPTRA_SS_WRAPPER outside *caliptra_ss_top* (see [Memory Requirements](#memory-requirements)).

The area is expressed in KGE (kilo gate equivalents): the synthesized area divided by the area of one minimum-drive 2-input NAND (NAND2) cell in the same standard-cell library, in thousands. Sequential Area includes the memory macros, so Memory Area is a subset of Sequential Area; Total Area is the sum of Combinational and Sequential Area. Memory Area is memory macro area expressed in NAND2 equivalents, not logic gates.

The target foundry technology node is an industry standard, advanced technology node.

*Table: Netlist synthesis data*

| IP Name | Combinational Area (KGE) | Sequential Area (KGE) | Memory Area (KGE) | Total Area (KGE) | Instance Count |
|-|-|-|-|-|-|
| CALIPTRA_SS_WRAPPER | 2133 | 25576 | 23086 | 27709 | 1556773 |

ROM area (Caliptra ROM and MCU ROM) is not accounted for in the above table.

NOTE: RTL2Syn formality is not run as of now, we will update the results once we have run the flow.

## Recommended LINT rules

A standardized set of lint rules is used to sign off on each release. The lint policy may be provided directly to integrators upon request to ensure lint is clean in the SoC.

### Known Lint Issue

The following lint violations are known and expected in the current implementation:

#### Signal Width Mismatches
| Location | Description | Justification |
|----------|-------------|---------------|
| [mcu_mbox_csr.sv:271](../src/mci/rtl/mcu_mbox_csr.sv#L271) | Signal width mismatch | MSB on RHS will be optimized out during synthesis |

#### Undriven signals
These are undriven signals and deemed to be OK. If exposed to SoC leave unconnected when integrating.

| Location | Signal | Justification |
|----------|--------|---------------|
| [`el2_veer.sv`](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/riscv_core/veer_el2/rtl/el2_veer.sv) | `sb_axi_bready_ahb` | Caliptra Core internal RV processor uses AHB, not AXI interface, so AXI is unconnected|
| [`el2_veer.sv`](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/riscv_core/veer_el2/rtl/el2_veer.sv) | `ifu_axi_bready_ahb` | Caliptra Core internal RV processor uses AHB, not AXI interface, so AXI is unconnected |
| [`el2_veer.sv`](https://github.com/chipsalliance/caliptra-rtl/blob/main/src/riscv_core/veer_el2/rtl/el2_veer.sv) | `lsu_axi_bready_ahb` | Caliptra Core internal RV processor uses AHB, not AXI interface, so AXI is unconnected |


# Trademark Compliance

## SoC Integration Requirements

This section defines a table of integration requirements that are mandatory for an integrator's design to receive the Caliptra Subsystem Trademark. Integrators must read and comply with the guidance defined through this specification and in the [Caliptra Subsystem Hardware Specification](./CaliptraSSHardwareSpecification.md) to successfully integrate Caliptra Subsystem in their design. The purpose of this table is to remove ambiguity around integration requirements and to provide a deterministic reference for confirming compliance. Adherence to these integration requirements does not solely guarantee a secure integration of Caliptra Subsystem. In addition to following these requirements, integrators must complete a security audit of their integrated design to verify the security of their design.

| Category          | Originating Block     | Requirement                                                                                                                                                                                                                                                                                                                                                                                                                                                                               | Rationale     |
| :--               | :--                   | :--                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | :--           |
| CSS_Clk_1         | I3C                   | The clock frequency of primary input clock `cptra_ss_clk_i` must be a minimum of 333 MHz if I3C is being used by the SoC, and a minimum of 60 MHz if I3C is not being used by the SoC. SoCs with non-zero SCL PAD→D or SDA Q→PAD timing delays may require a higher minimum frequency to meet the 12 ns tSCO constraint, described further in [I3C Core Physical Layer](https://chipsalliance.github.io/i3c-core/phy.html#common-phy-layer). <br><br>Introduced in [v2.0.1, line 489](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L489). | Functionality |
| CSS_Clk_2         | Caliptra Subsystem    | MCU SRAM and Mailbox memories were RDC verified with the Caliptra Subsystem RDC output clock, `cptra_ss_rdc_clk_cg_o` as the clock source. Integrators should use this as the clock source for MCU SRAM and MCU MBOX to avoid RDC issues; a different clock source may be used during SRAM initialization if it provides equivalent reset-domain crossing safety. <br><br>Introduced in [v2.0, line 486](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L486). | Timing |
| CSS_Clk_3         | Caliptra Subsystem    | The core clock (`cptra_ss_clk_i`) frequency must be at least twice the TCK clock frequency of each JTAG TAP endpoint so that JTAG data passes correctly through the DMI synchronizers. <br><br>Introduced in [v2.0.1, line 2509](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2509). | Timing |
| CSS_Clk_4         | USB                   | The USB PHY clock (`cptra_ss_usb_utmi_clk_i` for UTMI or `cptra_ss_usb_ulpi_clk_i` for ULPI) must be 60 MHz. <br><br>Introduced in v2.2. | Functionality |
| CSS_Rst_1         | Caliptra Subsystem    | Caliptra Subsystem reset input `cptra_ss_rst_b_i` must assert for a minimum duration of 32 clock cycles. <br><br>Introduced in [v2.0, line 2392](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2392). | Functionality |
| CSS_Rst_2         | Caliptra Subsystem    | Caliptra Subsystem reset input `cptra_ss_rst_b_i` must be deasserted synchronous to `cptra_ss_clk_i`. <br><br>Introduced in [v2.0, line 508](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L508). | Timing |
| CSS_Rst_3         | Caliptra Subsystem    | `cptra_ss_rst_b_o` must be used for memory logic connected to MCU SRAM or MCU MBOX to avoid RDC corruption. <br><br>Introduced in [v2.0, line 520](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L520). | Timing |
| CSS_Rst_4         | MCI                   | Integrators must not issue a warm reset (toggle `cptra_ss_rst_b_i`) until both Caliptra and MCU have each received and successfully loaded at least one firmware image. Resetting before firmware initialization risks execution from uninitialized SRAM. <br><br>Introduced in [v2.0, line 511](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L511). | Functionality |
| CSS_Rst_5         | MCI                   | SoC should not assert `cptra_ss_rst_b_i` until after `cptra_ss_mcu_halt_status_o` is asserted to guarantee MCU is idle and no outstanding AXI transactions. <br><br>Introduced in [v2.0, line 512](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L512). | Functionality |
| CSS_Pwr_1         | Caliptra Subsystem    | `cptra_ss_pwrgood_i` must be generated by the power management unit or system power controller to properly reflect SoC power condition. <br><br>Introduced in [v2.0, line 533](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L533). | Functionality |
| CSS_Pwr_2         | Caliptra Subsystem    | `cptra_ss_pwrgood_i` deassertion must be synchronous to `cptra_ss_clk_i` to prevent metastability issues. <br><br>Introduced in [v2.0, line 526](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L526). | Timing |
| CSS_Pwr_3         | Caliptra Subsystem    | SRAMs must NOT go through BIST or repair flows across a warm reset; SRAM repair must occur during cold reset before deasserting `cptra_ss_rst_b_i`. <br><br>Introduced in [v2.0, line 645](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L645). | Functionality |
| CSS_Axi_1         | Caliptra Subsystem    | AXI DATA WIDTHS of all components (both manager and subordinate interfaces) connected to the AXI interconnect must be unmodified from the default configuration, as alternative data width values are unverified. <br><br>Introduced in [v2.0, line 1597](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1597). | Functionality |
| CSS_Axi_2         | MCI                   | AXI ADDR_WIDTH must be wide enough to fully address the MCI address space. <br><br>Introduced in [v2.0, line 1601](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1601). | Functionality |
| CSS_Axi_3         | MCI                   | MCI base address must align to the MCI total addressable space calculated from MCU_SRAM_OFFSET + MCU_SRAM_SIZE. <br><br>Introduced in [v2.0, line 1605](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1605). | Functionality |
| CSS_Axi_4         | Caliptra Subsystem    | ARUSER and AWUSER (32-bit) must be passed unmodified through the AXI interconnect to all AXI subordinates for secure access filtering. <br><br>Introduced in [v2.0, line 551](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L551). | Threat Model |
| CSS_Axi_5         | Caliptra Subsystem    | AXI ID width at each MCU manager interface must not be modified from configured values (IFU_BUS_TAG: 3, LSU_BUS_TAG: 3, SB_BUS_TAG: 1). <br><br>Introduced in [v2.0, line 553](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L553). | Functionality |
| CSS_Axi_6         | Caliptra Subsystem    | The SoC AXI interconnect routing policy must prevent untrusted AXI managers from being routed to Caliptra Subsystem subordinate interfaces. While each block performs its own AXI USER-based access filtering, the interconnect routing policy is required as a first line of defense. <br><br>Introduced in v2.2. | Threat Model |
| CSS_Axi_7         | MCI                   | `cptra_ss_strap_mcu_lsu_axi_user_i` and `cptra_ss_strap_mcu_ifu_axi_user_i` must be driven from constant, non-software-programmable sources throughout the boot session. These straps directly define the MCU's outgoing ARUSER and AWUSER identity and must not be routed through mutable logic. See [Strap Timing Requirements](#strap-timing-requirements) and [Connecting AXI Interconnect](#connecting-axi-interconnect). <br><br>Introduced in [v2.0.2+1.doc, line 317](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.2+1.doc/docs/CaliptraSSIntegrationSpecification.md?plain=1#L317). | Threat Model |
| CSS_Axi_8         | MCI                   | When using [MCU No ROM Config](#mcu-no-rom-config), `cptra_ss_strap_mci_soc_config_axi_user_i` must identify the designated trusted SoC configuration agent, which must be distinct from the MCU. When using [No Caliptra Core Config](#no-caliptra-core-config), `cptra_ss_strap_mcu_sram_config_axi_user_i` must identify the designated trusted SoC firmware-provisioning agent, which must be distinct from the MCU. The SoC must prevent all other agents from generating AXI transactions that match either configured identity. `cptra_ss_strap_mci_soc_config_axi_user_i` must be 0 when no SoC configuration agent is authorized; its `32'hFFFF_FFFF` debug wildcard must not be used in production. <br><br>Introduced in [v2.0, line 1995](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1995); [v2.0, line 2019](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2019). | Threat Model |
| CSS_Axi_9         | MCI                   | For each instantiated MCI mailbox, integrators must define the subset of trusted AXI users permitted to access it. Before any SoC agent uses the mailbox, integrators must either configure the trusted-user list at integration time with `SET_MCU_MBOX{0,1}_AXI_USER_INTEG` and `MCU_MBOX{0,1}_VALID_AXI_USER`, or program and lock `MBOX*_VALID_AXI_USER` with `MBOX*_AXI_USER_LOCK`. All identities outside the defined trusted-user subset must remain unauthorized. See [MCU Mailbox Limited Trusted AXI users](#mcu-mailbox-limited-trusted-axi-users). <br><br>Introduced in [v2.0, line 1829](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1829). | Threat Model |
| CSS_Axi_10        | Caliptra Subsystem    | The SoC must drive a defined 32-bit ARUSER or AWUSER identity on every AXI request that can reach an AXI_USER-filtering Caliptra Subsystem block: MCI (including MCU SRAM and MCI mailboxes), Fuse Controller, I3C, or USB. The AXI_USER identity must identify the originating AXI agent and must not be replaced with other transaction metadata. This requirement is additive to, and does not replace, the Caliptra Core AXI_USER requirements. See [Connecting AXI Interconnect](#connecting-axi-interconnect). <br><br>Introduced in v2.2. | Threat Model |
| CSS_Axi_11        | Caliptra Subsystem    | AXI_USER identities configured as authorized users for MCI, Fuse Controller, I3C, or USB must uniquely identify a single AXI agent or trust domain. The SoC must prevent an agent from generating an ARUSER or AWUSER value assigned to another agent, and must ensure that every possible AXI_USER value generated by an unauthorized agent cannot match a configured authorized identity. This requirement is additive to, and does not replace, the Caliptra Core AXI_USER requirements. <br><br>Introduced in v2.2. | Threat Model |
| CSS_Axi_12        | USB, I3C              | Production parts must enforce an irrevocable AXI access policy using the supplied AXI USER filters and/or SoC AXI interconnect mapping/connectivity that removes all access paths from unauthorized accessors. See [USB and I3C AXI Access Control](#usb-and-i3c-axi-access-control). <br><br>Introduced in v2.2. | Threat Model |
| CSS_Axi_13        | USB                   | The USB Combo (`cptra_ss_usb_combo_s_axi_if`) and DEV0 memory (`cptra_ss_usb_dev0_mem_s_axi_if`) AXI interfaces must be isolated from the general SoC fabric. Only MCU LSU and Caliptra DMA may have an access path to them. See [USB and I3C AXI Access Control](#usb-and-i3c-axi-access-control). <br><br>Introduced in v2.2. | Threat Model |
| CSS_Axi_14        | I3C, USB              | The deassertion of the selected recovery `payload_available` input to Caliptra (`cptra_ss_i3c_recovery_payload_available_i` or `cptra_ss_usb_recovery_payload_available_i`) must be visible to Caliptra before the AXI `RLAST` of the final DMA read burst that drains the current published payload. This also applies to SoC logic that combines or replaces the indication (CSS_I3C_1). Otherwise, the DMA can issue a spurious AXI read request for the next payload before that payload is available. See [OCP Streaming Boot Payloads](CaliptraSSHardwareSpecification.md#ocp-streaming-boot-payloads). <br><br>Introduced in v2.2. | Functionality |
| CSS_Axi_15        | Caliptra Core         | MCU must be the only AXI manager interface with direct access to the Caliptra AXI subordinate through the AXI interconnect; other SoC agents must make requests through MCU. The sole exception is the no-ROM configuration; for this case, follow the requirements defined in [MCU No ROM Config](#mcu-no-rom-config). <br><br>Introduced in v2.2. | Threat Model |
| CSS_USB_1         | USB                   | All USB AXI filtering inputs (`cptra_ss_usb_combo_enable_axi_user_filtering_i`, `cptra_ss_usb_dev1_enable_axi_user_filtering_i`, `cptra_ss_usb_combo_priv_axi_users_i`, `cptra_ss_usb_dev1_priv_axi_users_i`) shall follow the requirements in [AXI USER Filtering](#axi-user-filtering). <br><br>Introduced in v2.2. | Threat Model |
| CSS_USB_2         | USB                   | MCU LSU and Caliptra DMA shall be authorized Combo accessors. The designated SoC firmware owner shall be a DEV1 accessor; MCU LSU is an optional DEV1 accessor. See [AXI USER Filtering](#axi-user-filtering) for complete guidance. <br><br>Introduced in v2.2. | Functionality |
| CSS_USB_3         | USB                   | [AXI Access Restrictions](#axi-access-restrictions) must be enforced on all four USB AXI interfaces. <br><br>Introduced in v2.2. | Threat Model |
| CSS_USB_4         | USB                   | `PHY_MODE` must be programmed once after reset, before `HUB_DCON` is set, and must not change after that. See [USB PHY Mode Selection](#usb-phy-mode-selection). <br><br>Introduced in v2.2. | Functionality |
| CSS_USB_5         | USB                   | DEV0 `DCON` and `DEV_EN` must be set and cleared together in the same register write. See [USB DEV0 Enable and Connect](#usb-dev0-enable-and-connect). <br><br>Introduced in v2.2. | Threat Model |
| CSS_USB_6         | USB                   | During a hitless update or any other MCU-only reset, MCU firmware must not disconnect DEV0. New DEV0 descriptors are allowed only through a hub port 1 reset. See [USB DEV0 Enable and Connect](#usb-dev0-enable-and-connect). <br><br>Introduced in v2.2. | Threat Model |
| CSS_USB_7         | USB                   | MCU is brought out of reset before DEV1 FW and shall do its cold boot runtime FW reconfiguration of USB before DEV1 FW is brought up. See [USB DEV0 Enable and Connect](#usb-dev0-enable-and-connect)| Threat Model |
| CSS_USB_8         | USB                   | A USB bus reset, DEV0 port reset, or DEV0 disconnect that occurs while a Caliptra DMA read of `INDIRECT_FIFO_DATA` is incomplete can block the Combo AXI interface until a Caliptra Subsystem reset. The Caliptra watchdog then expires and Caliptra reports a fatal error. MCU firmware can hang when it accesses the Combo interface to report the error in `DEVICE_STATUS`. The SoC must handle this condition as a Caliptra Subsystem fatal error; see [Caliptra Subsystem error handling flow](#caliptra-subsystem-error-handling-flow) and the [Programmer's Guide](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_Programmers_Guide.md#axi-access-and-diagnostics). <br><br>Introduced in v2.2. | Functionality |
| CSS_Mem_1         | Caliptra Subsystem    | SRAMs must be instantiated outside of the Caliptra Subsystem boundary and connected via memory export interfaces. <br><br>Introduced in [v2.0, line 638](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L638). | Functionality |
| CSS_Mem_2         | Caliptra Subsystem    | All entries in SRAM must be initialized to 0 value prior to deasserting `cptra_ss_rst_b_i` during cold reset. <br><br>Introduced in [v2.0, line 645](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L645). | Functionality |
| CSS_Mem_3         | MCI                   | MCU SRAM size must be a minimum of 4KB and maximum of 2MB, configured via `MCU_SRAM_SIZE_KB` parameter. <br><br>Introduced in [v2.0, line 1379](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1379). | Functionality |
| CSS_Mem_4         | MCU                   | MCU ROM write-enable (we) and write-data (wdata) signals must be left unconnected as MCU ROM has no write support. <br><br>Introduced in [v2.0, line 240](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L240). | Functionality |
| CSS_Mem_5         | MCI                   | MCU MBOX SRAM sizes are set via `MCU_MBOX0_SIZE_KB` and `MCU_MBOX1_SIZE_KB` parameters and must be configured with a maximum size of 2MB each. <br><br>Introduced in [v2.0, line 1393](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1393); [v2.0, line 1396](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1396). | Functionality |
| CSS_Mem_6         | Caliptra Subsystem    | An SoC-provided external staging area used in place of the MCU MBOX SRAM must implement an equivalent one-way ownership handoff. Once the image is loaded, the SoC must lock the staging area for exclusive Caliptra Core access. The lock must prevent all other agents from reading or writing the staging area and may be released only by Caliptra Core. When Caliptra Core does NOT have the access lock, all Caliptra Core reads shall return 0s or AXI errors. See [Caliptra External Staging Area](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#external-staging-area). <br><br>Introduced in v2.2. | Threat Model |
| CSS_Mem_7         | MCI                   | MCU ROM patch SRAM size is set via the `MCU_ROM_PATCH_SRAM_SIZE_KB` parameter and must be configured with a maximum size of 2MB. Setting it to 0 removes the patch SRAM; `cptra_ss_mcu_rom_patch_sram_req_if` must then be left unconnected. If present, the patch SRAM must only be reachable through `cptra_ss_mcu_rom_patch_sram_req_if`. <br><br>Introduced in v2.2. | Functionality |
| CSS_FC_1          | Fuse Controller       | Secret fuse fields (UDS and Field-Entropy) and their corresponding flip-flops must be excluded from the scan chain (both scan-in and scan-out paths). See [FC Integration Requirements](#fc-integration-requirements) for the set of signals to exclude. This requirement parallels the Caliptra Core scan exclusion requirement for device keys. <br><br>Introduced in [v2.0, line 889](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L889). | Threat Model |
| CSS_FC_2          | Fuse Controller       | Buffering flops for SECRET_MANUF_PARTITION, SECRET_PROD_PARTITION_0-3, and SECRET_LC_TRANSITION must be excluded from the scan chain. See [FC Integration Requirements](#fc-integration-requirements) for the set of signals to exclude. <br><br>Introduced in [v2.0, line 893](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L893). | Threat Model |
| CSS_FC_3          | Fuse Controller       | The `otp_broadcast_o` output register and the secret partition buffer registers that drive it must be excluded from the scan chain. Within the Caliptra Subsystem, its propagation to Caliptra Core is combinational only; any repeater flops that backend implementation inserts on this path, for example for timing or signal strength, shall also not be on the scan path. See [FC Integration Requirements](#fc-integration-requirements) for the exact registers to exclude. <br><br>Introduced in [v2.0, line 897](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L897). | Threat Model |
| CSS_FC_4          | Fuse Controller       | The scrambler key register (`u_otp_ctrl_scrmbl.key_state_q`), the only register loaded from the PRESENT cipher keys in `otp_ctrl_part_pkg.sv`, must be excluded from the scan chain. See [FC Integration Requirements](#fc-integration-requirements) for the exact registers to exclude. <br><br>Introduced in [v2.0, line 898](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L898). | Threat Model |
| CSS_FC_5          | Fuse Controller       | Caliptra Core must be the only entity that can perform FIPS zeroization of UDS and Field Entropy. Note: per ISO 19790:2025 (as adopted by FIPS), zeroization of identity keys is not mandated; this requirement applies only when zeroization is supported by the SoC. <br><br>Introduced in [v2.1, line 1093](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1093). | Functionality |
| CSS_FC_6          | Fuse Controller       | As part of OTP gasket implementation for all fuse partitions containing secrets that must be zeroized, integrators MUST implement zeroization of the corresponding Error Correction Code (ECC) bits inside fuse macros per FIPS guidelines. Refer to [FIPS Zeroization Sequence For ECC](#fips-zeroization-sequence-for-ecc) for more details. <br><br>Introduced in [v2.1, line 1091](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1091). | Functionality |
| CSS_FC_7          | Fuse Controller       | `cptra_ss_strap_generic_0_i` must encode the idle bit location and STATUS register offset for fuse controller. <br><br>Introduced in [v2.0.1, line 296](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L296). | Functionality |
| CSS_FC_8          | Fuse Controller       | `cptra_ss_strap_generic_1_i` must provide the address of the CMD register for fuse controller. <br><br>Introduced in [v2.0.1, line 297](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L297). | Functionality |
| CSS_FC_9          | Fuse Controller       | The OTP macro or wrapper must be compliant with requirements for burn semantics and word-level rewrites as described in [Life Cycle OTP Programming Behavior and Integrator Responsibilities](#life-cycle-otp-programming-behavior-and-integrator-responsibilities). <br><br>Introduced in [v2.0.2, line 1250](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.2/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1250). | Functionality |
| CSS_FC_10         | Fuse Controller       | Fuse map addresses for `SECRET_MANUF_PARTITION` and `SECRET_PROD_PARTITION_0`-`SECRET_PROD_PARTITION_3` must not be modified. The Fuse Controller filter relies on these addresses being fixed for access control to the secret partitions containing UDS seed and field entropy. <br><br>Introduced in v2.2. | Threat Model |
| CSS_FC_11         | Fuse Controller       | The total number of fuse partitions configured by the integrator must fit within the available error bits in the Fuse Controller `STATUS` register. Each additional partition consumes one error bit; integrators extending the fuse map must verify the partition count does not exceed available `STATUS` bits. <br><br>Introduced in [v2.0.1, line 1215](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1215). | Functionality |
| CSS_FC_12         | Fuse Controller       | The integrator must implement the fuse macro wrapper such that it aligns with the Fuse Controller protocol and supports operations including zeroization (data, zeroization marker, digest, and ECC bits) and macro error reporting. The wrapper provided in the caliptra-ss testbench is a model only and must be replaced for production integration. <br><br>Introduced in [v2.0, line 1036](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1036); [v2.1, line 1091](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1091). | Functionality |
| CSS_FC_13         | Fuse Controller       | The Fuse Controller performs digest-based integrity checking only for hardware (HW) partitions. The integrator must provide integrity checking of each software (SW) partition after its SW digest is programmed and the partition is locked. Implement the check in the fuse macro wrapper or in MCU ROM during initialization. Partitions without a digest do not require this check. <br><br>Introduced in v2.2.                                                                                                                                                                                                                                                               | Threat Model |
| CSS_FC_14         | Fuse Controller       | Any change to the number of fuse partitions or partition definitions must be produced by the Caliptra fuse-generation Python script (not via hand edits to generated RTL). <br><br>Introduced in [v2.0, line 1003](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1003). | Trademark Compliance |
| CSS_FC_15         | Fuse Controller       | Integrators must define, document, and implement a manufacturing plan that aligns fuse provisioning sequencing with the lifecycle states in which each partition can legally be provisioned. <br><br>Introduced in v2.2. | Functionality |
| CSS_FC_16         | Fuse Controller       | Access to the Fuse Controller must be restricted to Caliptra Core and the MCU, to prevent access to non-secret fuses (such as PK revocation) that impact device policy. Integrators must add interconnect policies or isolation logic to prevent other SoC agents from accessing the Fuse Controller registers and storage. This requirement is additive to the existing AXI User filtering logic defined in [Programming Interface](#programming-interface-1). NOTE: The DAI for Fuse Controller requires AXI write access, even for fuse read operations, so simply disabling AXI write access to non-secret Fuse Controller partitions is insufficient for meeting this requirement. All access by entities other than Caliptra or MCU must be disabled. <br><br>Introduced in v2.2. | Threat Model |
| CSS_FC_17         | Fuse Controller       | OTP scrambling constants in `otp_ctrl_part_pkg.sv` (`RndCnstKey`, `RndCnstDigestConst`, `RndCnstDigestIV` - the PRESENT cipher keys and digest constants/IVs) must be regenerated by each integrator using [gen_fuse_ctrl_partitions.py](../tools/scripts/fuse_ctrl_script/gen_fuse_ctrl_partitions.py) with a unique private 256-bit seed. The seed must be generated by a cryptographically secure random number generator. Integrators apply the seed by manually replacing the top-level `seed` value (a decimal string) in [src/fuse_ctrl/templates/otp_ctrl_mmap.hjson.tpl](../src/fuse_ctrl/templates/otp_ctrl_mmap.hjson.tpl) before running the partition generator. This seed affects the generation of fuse ctrl synthesizable collateral as described in [gen_fuse_ctrl_partitions.md](../tools/scripts/fuse_ctrl_script/gen_fuse_ctrl_partitions.md), which includes the hardware scrambler constants that are used to implement fuse obfuscation for secret partitions as a defense-in-depth measure. Shipping the open-source default constants would cause all devices to share the same OTP scrambling key, enabling decryption of secret partitions (UDS, field entropy, LC tokens) if the defaults were known. Integrators must maintain privacy of the seed and collateral containing it or the derived scrambling constants, including the edited template, generated `src/fuse_ctrl/data/otp_ctrl_mmap.hjson`, and generated `src/fuse_ctrl/rtl/otp_ctrl_part_pkg.sv`. <br><br>Introduced in v2.2. | Threat Model |
| CSS_FC_18         | Fuse Controller       | Integrators must connect SoC-level tamper-detection sources to `cptra_ss_lc_esclate_scrap_state0_i`/`cptra_ss_lc_esclate_scrap_state1_i` to satisfy FIPS 140-3 tamper-response requirements. `caliptra_ss_otp_state_valid_o` is driven low whenever a Fuse Controller fatal error occurs or `lc_escalate_en` is asserted, so integrators must not rely on OTP-derived life-cycle state while it is deasserted. <br><br>Introduced in [v2.0, line 1221](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1221). | Threat Model |
| CSS_FC_19         | Fuse Controller       | The `cptra_ss_FIPS_ZEROIZATION_PPD_i` physical pin can trigger irreversible state transitions. Integrators should include glitch mitigation on this pin (e.g., analog filtering, synchronization, and multi-cycle qualification) so a transient glitch cannot cause unintended FIPS zeroization. <br><br>Introduced in v2.2. | Functionality |
| CSS_FC_20         | Fuse Controller       | The Fuse Controller instantiates a single scrambler (`u_otp_ctrl_scrmbl`) that is time-multiplexed across all partitions, so its working registers cannot be excluded per partition. Exclude only these three registers from the scan chain: `data_state_q` (64b), `data_shadow_q` (64b) and `digest_state_q` (64b), 192 flops in total. The PRESENT round-function logic, the scrambler FSM and the arbiter do not need to be excluded, and the scrambler key registers are already covered by the PRESENT cipher key requirement in this table. Partition contents pass through these registers in the clear while being descrambled. The debug intent strap prevents UDS and Field Entropy from being sensed, but `SECRET_LC_TRANSITION` is intentionally still sensed so that the Life Cycle Controller retains its transition tokens, so the RMA token digest reaches these registers in every debug scenario. <br><br>Introduced in v2.2. | Threat Model |
| CSS_FC_21         | Fuse Controller       | The `cptra_ss_otp_dft_en_o` output is provided to enable debug capabilities in the fuse macro wrapper logic. It is asserted only in the `TEST_UNLOCKED*` life cycle states, and is not re-asserted in later states where secrets may have been provisioned. Integrators must use this signal, rather than `cptra_ss_soc_dft_en_o`, to gate the fuse macro wrapper DFT interface. <br><br>Introduced in v2.2. | Threat Model |
| CSS_LCC_1         | Life Cycle Controller | LC transition token scan exclusions must follow [LC Integration Requirements](#lc-integration-requirements). <br><br>Introduced in [v2.0, line 1231](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1231). | Threat Model |
| CSS_LCC_2         | Life Cycle Controller | `Allow_RMA_or_SCRAP_on_PPD` GPIO strap must be tied to 0 if not being used to prevent breaking LC controller's internal FSM. <br><br>Introduced in [v2.0, line 1222](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1222). | Functionality |
| CSS_LCC_3         | Life Cycle Controller | The `Allow_RMA_or_SCRAP_on_PPD` and escalation input pins (`esc_scrap_state0`, `esc_scrap_state1`) can trigger irreversible lifecycle transitions (e.g., SCRAP). Integrators should include glitch mitigation on these inputs (e.g., filtering, synchronization, multi-cycle qualification) so a transient glitch cannot cause unintended state transitions. <br><br>Introduced in [v2.0, line 1223](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1223). | Functionality |
| CSS_LCC_4         | Life Cycle Controller | SoC must acknowledge the external clock switch request only after `cptra_ss_clk_i` is switched, and must keep the acknowledgement equal to the request until the life cycle transition completes. <br><br>Introduced in [v2.0, line 1226](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1226). | Functionality |
| CSS_LCC_5         | Life Cycle Controller | All required tokens for state transitions must be programmed before the token partition is locked, as they cannot be updated afterward. <br><br>Introduced in [v2.1, line 1363](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1363). | Functionality |
| CSS_LCC_6         | Life Cycle Controller | If a volatile-unlock state transition method is used, the integrator's DFT/test infrastructure must account for the unlock state being lost on power cycle (volatile unlock is reflected only via `caliptra_ss_volatile_raw_unlock_success_o`, not in fuse-controller broadcast state). <br><br>Introduced in [v2.0.1, line 451](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L451). | Functionality |
| CSS_LCC_7         | Life Cycle Controller | The Life Cycle Controller debug-decoding signals must be used as gating logic in the SoC's DFT/DFD process so that debug authorization is enforced in the integrator's DFT/DFD flows. <br><br>Introduced in [v2.0.2, line 1760](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.2/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1760). | Functionality |
| CSS_LCC_8         | Life Cycle Controller | Once the Life Cycle Controller reaches `TEST_UNLOCKED0`, integrators must provision all required LCC TOKEN fuse partitions (e.g., transition tokens, RMA token) prior to locking the token partition. <br><br>Introduced in [v2.1, line 1363](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1363). | Functionality |
| CSS_LCC_9         | Life Cycle Controller | LCC transition TOKENs and `MANUF_DEBUG_UNLOCK` TOKENs must be generated from a cryptographically secure entropy source compliant with standards like [NIST SP 800-90A](https://csrc.nist.gov/pubs/sp/800/90/a/r1/final), [SP 800-90B](https://csrc.nist.gov/pubs/sp/800/90/b/final), [SP 800-90C](https://csrc.nist.gov/pubs/sp/800/90/c/4pd). <br><br>Introduced in [v2.0.1, line 1336](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1336). | Threat Model |
| CSS_LCC_10        | Life Cycle Controller | Integrators must decode `cptra_ss_lc_escalate_en_o` using its full `lc_ctrl_pkg::lc_tx_t` encoding (`On=4'b0101`, `Off=4'b1010`), treating any non-`Off` value as an active escalation, and must not implement a software or hardware path to clear it once asserted (it returns to `Off` only via system reset). If consumed outside the LC clock domain, it must be resynchronized with a multibit-preserving synchronizer rather than a per-bit 2FF sync. <br><br>Introduced in v2.2. | Threat Model |
| CSS_LCC_11        | Life Cycle Controller | Integrators must define, document, and implement SoC-level behavior in response to `cptra_ss_lc_escalate_en_o` assertion, propagating the same lockdown it triggers internally today (permanent lockout of Fuse Controller partitions and the Life Cycle Controller's KMAC interface) to other dependent SoC blocks (e.g., gating debug/DFT enables and key material, routing to system-level recovery). <br><br>Introduced in v2.2. | Threat Model |
| CSS_MCI_1         | MCI                   | `cptra_ss_mcu_halt_status_o` and `cptra_ss_mcu_halt_ack_o` must be looped back to their respective input ports unless the SoC supports MCU No ROM Config. An integrator that does not use the loopback must satisfy all applicable requirements in [MCU Halt Ack Interface](#mcu-halt-ack-interface), [MCU No ROM Config](#mcu-no-rom-config), and [MCU FW Boot Update](#mcu-fw-boot-update). The integrator must follow applicable recommendations in those sections unless it documents a technically sound rationale that demonstrates the alternative provides equivalent or better functionality and security. <br><br>Introduced in [v2.0, line 1942](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1942). | Functionality |
| CSS_MCI_2         | MCI                   | Errors connected to MCI aggregate error infrastructure must be level signals; pulses are not permitted. <br><br>Introduced in [v2.0, line 1669](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1669). | Functionality |
| CSS_MCI_3         | MCI                   | `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_o` must be looped back to `cptra_ss_cptra_generic_fw_exec_ctrl_2_mcu_i` unless the SoC controls MCU firmware updates. An integrator that does not use the loopback must satisfy all applicable requirements in [FW Execution Control Connections](#fw-execution-control-connections), [MCI Caliptra Core Connectivity Requirements](#mci-caliptra-core-connectivity-requirements), and [MCU FW Update Flows](#mcu-fw-update-flows). The integrator must follow applicable recommendations in those sections unless it documents a technically sound rationale that demonstrates the alternative provides equivalent or better functionality and security. <br><br>Introduced in [v2.0, line 604](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L604). | Functionality |
| CSS_MCI_4         | MCI                   | `cptra_ss_mci_cptra_rst_b_o` must be looped back to `cptra_ss_mci_cptra_rst_b_i` unless the SoC modifies Caliptra reset control. An integrator that does not use the loopback must satisfy all applicable requirements in [Caliptra Core Reset Control](#caliptra-core-reset-control), [MCI Integration Requirements](#mci-integration-requirements), and [Reset Ordering](#reset-ordering). The integrator must follow applicable recommendations in those sections unless it documents a technically sound rationale that demonstrates the alternative provides equivalent or better functionality and security. <br><br>Introduced in [v2.0, line 614](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L614). | Functionality |
| CSS_MCI_5         | MCI                   | SoC integrators must analyze RDC and CDC effects of any modification to Caliptra or MCU reset control to ensure safety of the logic against metastability. <br><br>Introduced in [v2.0, line 620](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L620). | Timing |
| CSS_MCI_6         | MCI                   | `SOC_DFT_EN` and `SOC_HW_DEBUG_EN` outputs are not guaranteed stable during scan mode. Integrators must not rely on their stability once scan mode is active and must independently stabilize any downstream DFT/debug control signals derived from them, per [DFT Reset Control](#mci-integration-requirements). <br><br>Introduced in [v2.0.2, line 1758](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.2/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1758). | Threat Model |
| CSS_I3C_1         | I3C                   | Connect `cptra_ss_i3c_recovery_payload_available_o` directly to `cptra_ss_i3c_recovery_payload_available_i`. If there is an external AXI streaming boot block, `cptra_ss_i3c_recovery_payload_available_o` can be combined with or completely replaced with SoC logic and connected to `cptra_ss_i3c_recovery_payload_available_i`. <br><br>Introduced in [v2.0, line 450](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L450). | Functionality |
| CSS_I3C_2         | I3C                   | Connect `cptra_ss_i3c_recovery_image_activated_o` directly to `cptra_ss_i3c_recovery_image_activated_i`. If there is an external AXI streaming boot block `cptra_ss_i3c_recovery_image_activated_o` can be combined with or completely replaced with SoC logic and connected to `cptra_ss_i3c_recovery_image_activated_i`. <br><br>Introduced in [v2.0, line 452](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L452). | Functionality |
| CSS_I3C_3         | I3C                   | FW shall program I3C's BCR, DCR, and PID via AXI. The PID shall be unique per device and follow MIPI I3C spec. The STATIC address must be programmed if the device plans on supporting SETDASA. <br><br>Introduced in v2.2. | Functionality |
| CSS_I3C_4         | I3C                   | The I3C core must be statically configured during the MCU boot flow as either an I3C Target or an AXI Recovery Interface; this selection is mutually exclusive and cannot be changed dynamically after boot. <br><br>Introduced in [v2.1.2+1.val.doc, line 2385](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1.2+1.val.doc/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2385). | Functionality |
| CSS_I3C_5         | I3C                   | If the SoC requires both AXI Recovery and standard I3C Target functionality, SoC can choose to reuse the Caliptra I3C core and configure it in "AXI Streaming boot" mode and it must be instantiated outside of Caliptra SS. To emphasize, this is NOT an I3C block when configured to AXI streaming boot mode. The internal I3C Target must be used for I3C Streaming Boot, while the "AXI streaming boot" block can be used to enable AXI streaming boot, for example, from a flash controller. <br><br>Introduced in [v2.1.2+1.val.doc, line 2386](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.1.2+1.val.doc/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2386). | Functionality |
| CSS_I3C_6         | I3C                   | I3C AXI access shall follow [I3C AXI USER Filtering](#i3c-axi-user-filtering). <br><br>Introduced in v2.2. | Threat Model |
| CSS_Tech_1        | MCU                   | `css_mcu0_dmi_jtag_to_core_sync.v` must be replaced with a technology-specific synchronizer that provides at least two synchronization stages and preserves reset behavior. The replacement must generate exactly one `clk`-cycle `reg_en` and `reg_wr_en` pulse for each synchronized JTAG read or write request. See CSS_Tech_6 for validation requirements. <br><br>Introduced in [v2.0, line 207](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L207). | Timing |
| CSS_Tech_2        | MCU                   | Technology-specific clock gaters must replace `css_mcu0_rvclkhdr`/`css_mcu0_rvoclkhdr` in `css_mcu0_beh_lib.sv` or set TECH_SPECIFIC_EC_RV_ICG. <br><br>Introduced in [v2.0, line 208](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L208). | Timing |
| CSS_Tech_3        | MCU                   | `css_mcu0_rvsyncss` in `css_mcu0_beh_lib.sv` must be replaced with a technology-specific synchronizer that provides at least two synchronization stages and preserves width, reset polarity, and reset values. See CSS_Tech_6 for validation requirements. <br><br>Introduced in [v2.0, line 209](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L209). | Timing |
| CSS_Tech_4        | MCI                   | Technology-specific replacements are required for the Caliptra Core synchronizers reused by MCI, including `caliptra_prim_flop_2sync`, and for clock-gating and reset-multiplexor cells (`caliptra_prim_rst_mux2`, see CSS_Tech_7). Synchronizer replacements must meet CSS_Tech_6; in particular, MCI reset-window, boot, halt, error, and firmware-update crossings require latency analysis. See [MCI Integration Requirements](#mci-integration-requirements). <br><br>Introduced in [v2.0, line 1639](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L1639). | Timing |
| CSS_Tech_5        | Caliptra Core         | Integrators must perform all technology-specific cell replacements documented as recommendations in the [Caliptra Core Integration Specification](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#Integrator-RTL-modification-requirements). All clock-gating, reset-multiplexor, and synchronizer cell replacements defined in that section are mandatory in Caliptra Subsystem integrations; synchronizer replacements must meet CSS_Tech_6 and reset-multiplexor replacements must meet CSS_Tech_7. <br><br>Introduced in [v2.0, line 212](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L212). | Functionality |
| CSS_Tech_6        | Caliptra Subsystem    | For every synchronizer replacement required by CSS_Tech_1, CSS_Tech_3, CSS_Tech_4, CSS_Tech_5, or CSS_Tech_8, the library implementation must implement synchronizer functionality that is equivalent to the replaced module. Additional synchronizer stages are permitted only after the integrator validates that its added destination-clock latency preserves reset and boot ordering, pulse/event delivery, asynchronous FIFO behavior, and multi-bit security-state behavior. The integrator owns CDC/RDC sign-off, targeted protocol simulation, and regression validation of every replaced instance and its downstream logic. <br><br>Introduced in v2.2. | Timing |
| CSS_Tech_7        | Caliptra Subsystem    | Integrators must replace the generic implementation behind every `caliptra_prim_rst_mux2` instance, including MCU instances reached through `css_mcu0_el2_prim_rst_mux2`, with explicitly instantiated technology-specific library cells qualified for glitchless reset multiplexing with static reset inputs. Subsystem builds map `css_mcu0_RV_PRIM_RST_MUX2_IMPL` to the shared Caliptra primitive; any standalone fallback or explicit MCU implementation override must meet the same requirements independently. Behavioral mux inference or a glitchless clock mux requiring toggling inputs is insufficient. Preserve the mapped cell through synthesis and PNR, and verify functional/scan select transitions using mapped-netlist review and gate-level simulation with timing delays; changing select while both reset inputs are deasserted must not assert the reset output. Follow the [Caliptra Core reset-mux replacement procedure](https://github.com/chipsalliance/caliptra-rtl/blob/main/docs/CaliptraIntegrationSpecification.md#reset-multiplexor-instantiation). <br><br>Introduced in v2.2. | Timing |
| CSS_Tech_8        | USB                   | Technology-specific replacements are required for the Caliptra Core primitives reused by USB: `caliptra_prim_flop_2sync` (including inside `caliptra_prim_fifo_async`), `caliptra_prim_clock_mux2`, and `caliptra_prim_rst_mux2` (see CSS_Tech_7). A technology-specific clock gater must replace `usb_and_icg` or be selected by defining `USB_USER_AND_ICG`; it must hold its output low while `clk_disable` is high and `te` is low, and pass the clock while `te` is high. Synchronizer replacements must meet CSS_Tech_6. <br><br>Introduced in v2.2. | Timing |
| CSS_Cfg_1         | Caliptra Subsystem    | Build processes must define the Verilog macro `CALIPTRA_MODE_SUBSYSTEM`. <br><br>Introduced in [v2.0.1, line 228](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L228). | Functionality |
| CSS_Cfg_2         | Caliptra Subsystem    | Build processes must define the Verilog macro `CALIPTRA_INTERNAL_TRNG`. Integrations of Caliptra Subsystem shall not use an external TRNG. The TRNG self-test threshold registers (`CPTRA_iTRNG_ENTROPY_CONFIG0` and `CPTRA_iTRNG_ENTROPY_CONFIG1`) MUST be set to non-zero values to enable entropy self-testing. These requirements supplement but do not replace any Caliptra Core Integration Requirements pertaining to Internal TRNG. <br><br>Introduced in v2.2. | Functionality |
| CSS_Cfg_3         | MCU                   | Integrators are permitted to reconfigure the MCU for their own needs per [MCU Core Configuration Customization](#MCU-Core-Configuration-Customization), but integrators shall not replace the MCU with any alternative microprocessor core. <br><br>Introduced in [v2.0.1, line 812](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L812). | Functionality |
| CSS_Cfg_4         | I3C                   | The Verilog macro `DISABLE_INPUT_FF` must NOT be defined. Defining it removes the synchronizer flip-flop on the I3C SCL input signal, creating a CDC violation. <br><br>Introduced in [v2.0.1, line 2305](https://github.com/chipsalliance/caliptra-ss/blob/css-v2.0.1/docs/CaliptraSSIntegrationSpecification.md?plain=1#L2305). | Functionality |
| CSS_Cfg_5         | Caliptra Subsystem    | Integrators must override the three JTAG IDCODE parameters `CPTRA_CORE_JTAG_IDCODE`, `MCU_JTAG_IDCODE`, and `LCC_JTAG_IDCODE` using unique, product-specific values. <br><br>Introduced in v2.2. | Functionality |
| CSS_Core_1        | Caliptra Core         | In addition to all requirements listed in this table, integrators must adhere to all integration requirements defined in the Caliptra Core Integration Specification. Caliptra Subsystem Integration Requirements supplement but do not replace any Caliptra Core Integration Requirements. <br><br>Introduced in [v2.0, line 755](https://github.com/chipsalliance/caliptra-ss/blob/css-gen2-v1.0/docs/CaliptraSSIntegrationSpecification.md?plain=1#L755). | Trademark Compliance |

# Terminology

| Abbreviation | Term                                   | Description                                                                                      |
|--------------|----------------------------------------|--------------------------------------------------------------------------------------------------|
| AXI          | Advanced eXtensible Interface          | A high-performance, high-frequency communication protocol                                        |
| I3C          | Improved Inter-Integrated Circuit      | A communication protocol for connecting sensors and other peripherals.                           |
| ECC          | Error Correction Code                  | A method of detecting and correcting errors in data storage and transmission.                    |
| RISCV        | Reduced Instruction Set Computer Five  | An open standard instruction set architecture based on established RISC principles.         |
| MCU          | Manufacturer Control Unit              | A small computer on a single integrated circuit containing a processor core, memory, and programmable input/output peripherals. |
| MCI          | Manufacturer Control Interface (for MCU)    | Manages the communication between the processor and the memory components.                       |
| FC           | Fuse Controller                        | A one-time programmable memory controller used for storing critical configuration data and security keys. |
| LCC          | Life Cycle Controller                  | Manages the different stages of the subsystem's lifecycle, including initialization, operation, and shutdown. |
