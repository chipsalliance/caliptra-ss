# caliptra_ss_usb_hs_dev_epinfo_rate_feedback

Suffix / message id: `USB_DMA_EPINFO_RATE_FEEDBACK`. Directed, High Speed,
hub + USBDC0. Code-coverage test for the `READ_EPINFO` decode of
`third_party/usb2/src/usb_hub_composite_device/RTL/RTL/usb_dma.m.vhdl` (the
copy the regression compiles, merged-coverage page `mod9.html`).

## Field encoding (resolved from the RTL)

`usb_dma` is built with `RAM_DATAWIDTH = 64`, so each EP-list read returns
two descriptor words. `epinfo_addr(2)` selects the word that is decoded. It is
`'1'` on a SETUP or when the endpoint's EPINUSE bit is set (lines 1167-1169).

| Bit, buffer 0 / buffer 1 | Field | Effect in READ_EPINFO |
|---|---|---|
| 28 / 60 | TR | toggle reset to DATA0 (usb2 #199) |
| 27 / 59 | RF | rate feedback (T = 0) or interrupt/isochronous (T = 1) |
| 26 / 58 | T | periodic |

When TR = 0, T = 0, RF = 1 and the endpoint is not EP0, the decode enters
rate-feedback mode. It clears the toggle and sets `epinfo_ratefeedbackmode`
(lines 350-353 / 384-387). In this integration that signal is left `open` at
`ip_xxx_3511_hs_mem_compound_structure.a.vhdl:1356`, so the only visible effect
is the toggle clear.

## Legs

Endpoint: EP5 OUT (physical index 10). EPBUFCFG stays single-buffered, so
EPINUSE is controlled only by firmware.

| Leg | Buffer | Descriptor | Host PID | Final EPTOGGLE[10] |
|---|---|---|---|---|
| 0 | 0 | Ordinary bulk prime | DATA0 | 1 |
| 1 | 0 | TR=0 T=0 RF=1 | DATA0 | 0 |
| 2 | 0 | Ordinary bulk prime | DATA0 | 1 |
| 3 | 0 | TR=1 bit27=1 | DATA0 | 0 |
| 4 | 1 | Ordinary bulk prime | DATA0 | 1 |
| 5 | 1 | TR=0 T=0 RF=1 | DATA0 | 0 |
| 6 | 1 | Ordinary bulk prime | DATA0 | 1 |
| 7 | 1 | TR=1 bit27=1 | DATA0 | 0 |
| 8 | 1 | Ordinary bulk prime | DATA0 | 1 |
| 9 | 1 | TR=1 bit27=0 | DATA0 | 1 |
| 10 | 0 | TR=1 bit27=0 | DATA0 | 1 |

Five ordinary bulk legs prime the device toggle to DATA1 before reset probes.
Leg 9 also leaves DATA1 and thus primes leg 10. The final two probes use TR
without RF, so RF cannot hide a missing TR decode in either descriptor word.
TR clears to DATA0 regardless of bit 27 in the pinned RTL
(chipsalliance/usb2#199). The host resets its EP5 OUT sequence bit to DATA0
before every eight-byte packet.

Firmware publishes a leg-qualified marker in `GENERIC_OUTPUT_WIRES_1` after
the descriptor and EPINUSE writes and readback. The host requires that marker
within 1 ms before each packet; it does not rely on a fixed inter-packet gap.

A missing required reset can make the device ACK and discard DATA0 as a
retransmission. Firmware then cannot complete all legs and fails. Any following
host leg also times out waiting for its ready marker. A missing final completion
still fails firmware, even though no host leg follows it.

## Not stimulated: lines 334, 356, 357

These lines need buffer 1 **and** endpoint 0, which is structurally impossible:

* For EP0, buffer 1 is only selected by a SETUP, and a SETUP takes the earlier
  branch at line 278.
* `usb_reg_if.m.vhdl:234` ties `reg_ep_bufinuse(1 downto 0)` to `'0'`.

They need a designer waiver. See `claude_md/40_usb_dma_epinfo_rate_feedback.md`,
which also raises the question of whether rate feedback is used in data-centre
parts at all.

## Files

| File | Note |
|---|---|
| `caliptra_ss_usb_hs_dev_epinfo_rate_feedback.c` | Arms each leg (descriptor plus EPINUSE), checks Active, payload and EPTOGGLE. Verdict is FAIL-only. |
| `caliptra_ss_usb_hs_dev_epinfo_rate_feedback.yml` | `+UVM_TESTNAME=caliptra_ss_usb_hs_dev_epinfo_rate_feedback_test` |
| `cptra_bringup.c` | Symlink to `../libs/usb/bringup/cptra_bringup.c` |
| `.../uvm/usb/caliptra_ss_usb_hs_dev_epinfo_rate_feedback_sequence.svh` | Eleven BULK OUTs; each waits for firmware readiness and must complete |
| `.../uvm/usb/caliptra_ss_usb_hs_dev_epinfo_rate_feedback_test.svh` | `endpoint_cfg[1]` re-stamped to EP5 BULK OUT |

## Run checks

Each run must complete all eleven legs without firmware FAIL messages or UVM
errors/fatals. The commands below use Playbook's `sim.log`; use `vcs_sim.log`
for the direct Makefile simulation target.

```
rg 'RF leg' mcu_console.log        # 11 x "armed" + 11 x "done", no FAIL
rg '^UVM_(ERROR|FATAL)' sim.log     # final counts must both be zero
rg 'USB_DMA_EPINFO_RATE_FEEDBACK' sim.log
```

Firmware asserts the table's final `EPTOGGLE[10]` value for every leg. A mismatch
fails the test; it is not report-only.

<!-- File contains AI-generated response based on internal company sources -->
