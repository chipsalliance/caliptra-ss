# USB frame toggle output test - full speed (dev0)

**Testcase:** `caliptra_ss_usb_fs_dev_frametoggle`

Full speed counterpart of `caliptra_ss_usb_hs_dev_frametoggle`.

## What this test is for

Checks the functionality of the `cptra_ss_usb_frametoggle_o` primary output of
`caliptra_ss_top` on a full speed link. Per
`docs/CaliptraSSIntegrationSpecification.md` that pin is the "USB
frame/microframe timing toggle. Toggles every 1 ms at full speed or 125 us at
high speed. If SOF is not seen, a timer will force the signal to toggle."

The pin is driven from `caliptra_ss_top .usb_frametoggle`, which is the
`u_hub_compound` `USB_FrameToggle` output. It is left unconnected at the DUT
instantiation in the testbench (port map deliberately empty) and is read by the
checker through a hierarchical reference instead.

The high speed suite already proves the pin moves at the 125 us microframe
rate. This suite proves the other half of the specified behaviour: that the same
output tracks the 1 ms frame period when the link negotiates full speed. A
frame timer hard-wired to the high speed divider would pass the HS test and fail
only here.

## Why a separate suite instead of a plusarg

The negotiated speed is fixed at build time on both sides and neither side can
be switched at run time:

| Side | Full speed setting |
|---|---|
| VIP host cfg | `high_speed_capable = 0` in `caliptra_ss_usb_fs_dev_frametoggle_test.svh`, so the VIP never offers the HS chirp |
| MCU firmware | `boot_usb_core_fs()` (sets `DEVCMDSTAT.PFSC`, suppressing the device K-chirp) instead of `boot_usb_core_hub()` |

A mismatch between the two stalls the chirp FSM, so the pair must agree. That
forces a separate test class, sequence and firmware image.

## Verdict ownership

Nothing in the firmware can check this output: the toggle is a pin, not a
register, and there is no firmware-visible frame-toggle status bit. The verdict
is entirely testbench side.

| Check | Where | What it proves |
|---|---|---|
| `CHK_FT_TOGGLES` | `caliptra_ss_usb_frametoggle_checker.sv` | The pin changes value at least 4 times. Catches a tied-off pin and a frame timer that never starts. |
| `CHK_FT_PERIOD` | same | Toggle-to-toggle interval is a 1 ms full speed frame (+/-20 %), measured in simulation time. A 125 us measurement here means the link came up at high speed. |
| `CHK_FT_SOF_ALIGN` | same | Every edge is preceded by an SOF token, so the toggle really is derived from USB frame timing rather than a free-running divider. |
| `CHK_FT_EVALUATED` | same | The observation window closed with all enabled checks actually evaluated. |
| `CHK_USB_FRAMETOGGLE_COMPOUND` / `_UNKNOWN` | `caliptra_ss_usb_sva.sv` | Structural path from the pin down to `u_hub_compound USB_FrameToggle`. |
| `check_device_speed("dev0", 2'b01)` | `caliptra_ss_usb_fs_dev_frametoggle_sequence.svh` | The link really did settle at full speed, which is what makes 1000 us the right expected period. |

The checker module itself is shared with the high speed suite and is unchanged:
it is already speed-parameterized through `+usb_frametoggle_period_us`.

## Timing budget - the part that matters

A full speed frame is 1 ms, 8x the high speed microframe, so every window in the
HS suite had to grow:

1. `obs_window_us = 4000` in the sequence. The checker needs 4 edges, i.e. 3
   intervals, which span about 3000 us of frame time; 4000 us leaves roughly
   1000 us of margin for the first edge to appear after SOF generation begins.
2. `USB_FRAMETOGGLE_IDLE_ITERS = 100000` in the firmware, 5x the high speed
   count for the 5x longer window. The loop must outlast `obs_window_us`,
   otherwise firmware halts first, the sequence never triggers
   `usb_frametoggle_obs_window_done`, the completeness guard never runs, and
   unevaluated checks pass silently - see
   `docs/handover/claude_md/16_usb_silent_fail_verdict_gap.md`.

## Flow

1. MCU boot, then `boot_usb_core_fs()` (hub RAM + HUB_EN, then USBDC0 with
   PFSC), then `usb_hub_connect()`.
2. Caliptra core bring-up, `usb_check_chip_id()`.
3. The host sequence waits for link ENABLED (bounded, 3000 us) and starts SOF
   generation. Without SOF the frame toggle has nothing to track.
4. The sequence holds a 4000 us observation window while the checker samples the
   pin; firmware idles and services bus resets throughout, logging progress
   every 5000 iterations.
5. On closing the window the sequence triggers `usb_frametoggle_obs_window_done`
   to release the checker's completeness guard, then checks `DEVCMDSTAT.Speed`.

## Files

| File | Role |
|---|---|
| `caliptra_ss_usb_fs_dev_frametoggle.c` | MCU firmware: FS bring-up and idle stimulus |
| `caliptra_ss_usb_fs_dev_frametoggle.yml` | Simulation run config: `+UVM_TESTNAME` plus the checker plusargs handed to `simv` by `run_caliptra_test.py` |
| `caliptra_ss_usb_fs_dev_frametoggle.mk` | Same checker plusargs for the Makefile / regression path; must stay in sync with the yml |
| `cptra_bringup.c` | Caliptra-side companion image |
| `.../uvm/usb/caliptra_ss_usb_fs_dev_frametoggle_test.svh` | UVM test class (FS cfg, sets the sequence) |
| `.../uvm/usb/caliptra_ss_usb_fs_dev_frametoggle_sequence.svh` | SVT VIP host sequence (link-up, SOF, observation window) |
| `.../testbench/caliptra_ss_usb_frametoggle_checker.sv` | TB checker owning the functional verdict (shared with the HS suite) |

## Running

```bash
source my_local_env.csh
./run_caliptra_test.py -test caliptra_ss_usb_fs_dev_frametoggle
grep -nE "TESTCASE (PASSED|FAILED)|UVM_ERROR|USB_FRAMETOGGLE_CHK" scratch/vcs_sim.log
```

## Known limitations

- `SOF_ALIGN_WINDOW` in the checker is a hardcoded 20 us. That is comfortable at
  high speed but is only 2 % of a full speed frame. If a future DUT revision
  lags its SOF by more than 20 us, `CHK_FT_SOF_ALIGN` will fail on tolerance
  rather than on a real defect; the window would then need to scale with the
  expected period. Disable with `+usb_frametoggle_no_sof_align` if that happens.
- The forced-toggle fallback timer described in the specification ("if SOF is
  not seen, a timer will force the signal to toggle") is still not covered by
  either speed leg. It needs its own test with SOF generation stopped and
  `CHK_FT_SOF_ALIGN` disabled.
- No `dev1` variant, per the standing rule on `fs_dev1_*` suites.

<!-- File contains AI-generated response based on internal company sources -->
