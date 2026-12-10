# USB TB PHY interface selection

`usb_top_tb` builds both DUT PHY paths. Each test uses one of them, chosen at
run time.

| Plusarg | Result |
|---|---|
| none | UTMI (default) |
| `+usb_phy_if=UTMI` | UTMI |
| `+usb_phy_if=ULPI` | ULPI |
| `+usb_phy_if=RAND` | UTMI or ULPI from the UVM seed |

## Rules

- `usb_base_test` resolves the selection into `usb_env_cfg.phy_if` after
  `configure_env_cfg()`. The log line `USB_PHY_IF` shows the result.
- A test that works on one PHY only calls `cfg.require_phy_if(...)` in
  `configure_env_cfg()`. A conflicting `+usb_phy_if` is fatal.
- The test locks the selection in `usb_phy_sel_if` at time zero. `usb_top_tb`
  is fatal if the selection is not locked before PHY clock lock, or if it
  changes later.
- Each mode models an SoC that has only that PHY. The unselected PHY clock
  (`utmi_clk` or `ulpi_clk`) is tied low for the whole test. The TB reports an
  error if it toggles.
- UTMI path: `usb_20_mac_if`, connected to the DUT `utmi_*` ports.
- ULPI path: `usb_20_ulpi_if` through the SVT ULPI transceiver
  (`usb_ulpi_phy_connection.svh`), connected to the DUT `ulpi_*` ports. The
  transceiver is held in `ULPIPOR` while UTMI is selected.
- `usb_env` gives the SVT host agent the interface of the selected path.
- Firmware or sequences select the DUT PHY with `ULPIDEBUG.PHY_MODE`. Its reset
  value selects UTMI.

## ULPI-only controls

- `+USB_ULPI_DDR`: ULPI DDR data mode.
- `+USB_CHECK_ULPI_SUSPEND_REQUEST`: enables the PIE suspend-request
  assertions in `usb_ulpi_phy_connection.svh`.
- The ULPI transceiver wiring follows the SVT example
  `tb_usb_svt_uvm_20_ulpi_phy` (free-running `PHYCLOCK`, `ULPICLOCK` to the
  link). All bus activity (suspend, resume, reset) comes from SVT sequences.
- ULPI runs set `usb_20_signal_interface_ulpi` on both SVT configurations,
  which enables the SVT ULPI protocol checks (`svt_usb_physical_ulpi_check`).

## ULPI tests

Each ULPI test reuses the UTMI test's UVM test and plusargs and adds
`+usb_phy_if=ULPI`. They cover L2 (suspend), where ULPI Low Power Mode makes
the PHY interface behave differently from UTMI.

| Test | UTMI equivalent |
|---|---|
| `usb_ulpi_fs_l2_bus_reset` | `usb_fs_l2_bus_reset` |
| `usb_ulpi_fs_l2_host_resume` | `usb_fs_l2_host_resume` |
| `usb_ulpi_fs_l2_remote_wake` | `usb_fs_l2_remote_wake` |
| `usb_ulpi_hs_l2_host_resume` | `usb_hs_l2_host_resume` |
| `usb_ulpi_hs_l2_remote_wake` | `usb_hs_l2_remote_wake` |

## Known issue

Before chipsalliance/usb2#157, the DUT link kept the LineState from its last
RX CMD (J) after a ULPI low-power exit and dropped the LineState it saw on
`data[1:0]` during low power. A bus state that started during low power
(Resume K or reset SE0) was never seen, because the PHY sends RX CMDs only for
later changes (ULPI 1.1 Figure 38). The L2 bus reset and host resume tests on
ULPI need that fix.
