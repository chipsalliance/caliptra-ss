# USB Frame/Microframe Toggle Output Test (HS, dev0)

**Testcase:** `caliptra_ss_usb_hs_dev_frametoggle`

## Overview

Checks the functionality of the `cptra_ss_usb_frametoggle_o` primary output of
`caliptra_ss_top`. Per `docs/CaliptraSSIntegrationSpecification.md` that pin is
the:

> USB frame/microframe timing toggle. Toggles every 1 ms at full speed or
> 125 us at high speed. If SOF is not seen, a timer will force the signal to
> toggle. **Clock:** `cptra_ss_usb_utmi_clk_i`.

The pin is driven from `caliptra_ss_top .usb_frametoggle`, which is the
`u_hub_compound` `USB_FrameToggle` output. Before this test it was left
unconnected in the testbench (`.cptra_ss_usb_frametoggle_o ()`, port map
deliberately empty), so no check in the regression had ever observed it.

This is a passive output-observer test: the host links up at high speed, starts
SOF generation and holds an observation window. No enumeration control
transfers are issued.

## Verdict Ownership

Firmware cannot check this output: the toggle is a pin, not a register, and
there is no firmware-visible frame-toggle status bit. The verdict is owned
entirely by the testbench.

| Check | Where | What it proves |
|---|---|---|
| `CHK_FT_TOGGLES` | `caliptra_ss_usb_frametoggle_checker.sv` | The pin changes value at least 4 times. Catches a tied-off pin and a frame timer that never starts. |
| `CHK_FT_PERIOD` | same | Toggle-to-toggle interval is a 125 us high speed microframe (+/-20 %), measured in simulation time. |
| `CHK_FT_SOF_ALIGN` | same | Every toggle edge follows an SOF token (PID `0xA5`) on the UTMI receive bus within 20 us, so the toggle really is frame derived and not a free-running UTMI divider. |
| `CHK_FT_EVALUATED` | same | The observation window closed with all enabled checks actually evaluated, so unevaluated checks cannot masquerade as a pass. |
| `CHK_USB_FRAMETOGGLE_COMPOUND` | `src/integration/asserts/caliptra_ss_usb_sva.sv` | Structural connectivity: the pin value equals `u_hub_compound.USB_FrameToggle` at all times after the 1 us sim-start waiver. |
| `CHK_USB_FRAMETOGGLE_UNKNOWN` | same | The pin is never X, i.e. it is actually driven. |
| `check_device_speed("dev0", 2'b10)` | host sequence | The link really negotiated high speed, so 125 us is the right expectation. Without it, a silent fallback to full speed would appear only as a confusing 1000 us period failure. |

The period is measured as elapsed simulation time rather than as a count of
UTMI clocks on purpose: the UTMI clock at that interface is VIP-generated
(`generate_clk = 1`) and has been observed at both 48 MHz and 60 MHz, so any
check expressed in clock counts would silently depend on a frequency this
testbench does not control. See the header of
`caliptra_ss_usb_fs_speed_checker.sv` for the full history of that mistake.

## Operation

1. The UVM test leaves `high_speed_capable = 1` (default) so the VIP host
   drives the HS chirp during bus reset and both sides settle at High Speed.
   `device_timeout` and `tend_to_end_delay_hs` are widened for software-polled
   firmware.
2. MCU firmware calls `boot_usb_core_hub()`, which performs hub bring-up
   phase 1 (HUB descriptor RAM + `HUB_EN`) and programs USBDC0 for normal HS
   operation (no `DEVCMDSTAT.PFSC`, so the device participates in the chirp).
3. Firmware calls `usb_hub_connect()` (phase 2, `HUB_CONNECT`) once USBDC0 is
   fully programmed, so the upstream host can see the hub.
4. The host sequence waits for the link to reach `ENABLED` (bounded by
   `link_up_timeout_us`, which raises a `uvm_error` on expiry), starts SOF
   generation, and holds an 800 us observation window - about 6 high speed
   microframes, against the 4 toggle edges the checker needs.
5. On closing the window the sequence triggers the global `uvm_event`
   `usb_frametoggle_obs_window_done`, which releases the checker's
   completeness guard, then checks `DEVCMDSTAT.Speed`.
6. Firmware idles servicing bus resets for `USB_FRAMETOGGLE_IDLE_ITERS`
   iterations - deliberately longer than the observation window so the
   sequence always gets to trigger that event - then halts via
   `csr_write_mpmc_halt()`.

## Test Components

| File | Description |
|------|-------------|
| `caliptra_ss_usb_frametoggle_checker.sv` | TB checker that owns the functional verdict (in `src/integration/testbench/`) |
| `caliptra_ss_usb_sva.sv` | Connectivity assertions pin vs `u_hub_compound` (in `src/integration/asserts/`) |
| `caliptra_ss_usb_hs_dev_frametoggle_sequence.svh` | SVT VIP host sequence (link-up, SOF, observation window) |
| `caliptra_ss_usb_hs_dev_frametoggle_test.svh` | UVM test class (HS cfg, sets the sequence) |
| `caliptra_ss_usb_hs_dev_frametoggle.c` | MCU firmware: bring-up and idle stimulus |
| `caliptra_ss_usb_hs_dev_frametoggle.yml` | Simulation run config: `+UVM_TESTNAME` plus the checker-enable plusargs (`+usb_frametoggle_check`, `+usb_frametoggle_period_us=125`), which is the list `run_caliptra_test.py` hands to `simv` |
| `caliptra_ss_usb_hs_dev_frametoggle.mk` | Same checker-enable plusargs for the Makefile / regression invocation path; must stay in sync with the yml |

## Run

```
cd $CALIPTRA_WORKSPACE
source caliptra_setup_env.csh
source my_local_env.csh
./run_caliptra_test.py -test caliptra_ss_usb_hs_dev_frametoggle
grep -nE "TESTCASE (PASSED|FAILED)|UVM_ERROR|USB_FRAMETOGGLE_CHK" scratch/vcs_sim.log
```

## Notes and Follow-ups

- The observation window (800 us) and the firmware idle count
  (`USB_FRAMETOGGLE_IDLE_ITERS`) were sized analytically from the 125 us
  microframe period and the `hs_clock` reference timeline. They should be
  confirmed against the first real run and trimmed if the first toggle edge
  arrives earlier than assumed, since window length is simulation time.
- The spec's forced-toggle fallback ("if SOF is not seen, a timer will force
  the signal to toggle") is **not** covered here. Proving it requires stopping
  SOF generation mid-run and showing the toggle continues; that is left to a
  follow-up test, and `CHK_FT_SOF_ALIGN` would correctly fail if it were
  attempted in this test.
- FS (1000 us) and `hs_dev1` variants are not implemented. The checker is
  already speed-parameterized via `+usb_frametoggle_period_us`, so an FS
  variant only needs the FS test/sequence pair and `=1000` in both its `.mk`
  and its yml.
