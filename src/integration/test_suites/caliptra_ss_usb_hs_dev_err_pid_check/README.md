# caliptra_ss_usb_hs_dev_err_pid_check

Corrupts the PID check field of a High-Speed bulk OUT to USBDC0 EP1.

## Coverage target

`usb_transfer_outcome_cg.cp_errortype` bin **`pid_encoding` (0x1)** of
`src/usb/coverage/usb_dev_ep_cov.sv`, assigned at `usb_pie.m.vhdl`, four assignment sites.

The bin was at zero before this test existed, because nothing in the
regression ever produced a protocol error on a device endpoint.

## Mechanism

Host-side `svt_usb_packet_exception` with
`error_kind == PID_CHECK_ERROR`. This is a standalone `error_kind` and
needs no sub-field. A USB PID byte carries its four type bits twice, once
inverted; breaking that relationship is what the device detects.



## Run

```
+UVM_TESTNAME=caliptra_ss_usb_hs_dev_err_pid_check_test
```

## No-SOF variant

`caliptra_ss_usb_hs_dev_err_pid_check_no_sof.yml` runs the same test and firmware
with `+usb_err_no_sof_before_recovery`. By default the recovery transfer waits
for the next SOF, so it starts in a new microframe. In this variant the
corrupted token is sent right after an SOF, and the recovery transfer
follows in the same microframe, with no SOF in between. The sequence fails the
test if an SOF was sent before the recovery transfer finished.

USB 2.0 8.4.6 lets the device answer again once it decodes the next good
token, so its ACK to the recovery transfer is correct. The VIP still reports
it as `unexpected_response_check` when no SOF came in between, so
`caliptra_ss_usb_err_recovery_ack_catcher` accepts that one report while the
recovery transfer runs, and no other. See `docs/CaliptraSSUSBErrorInjection.md`.

```
+UVM_TESTNAME=caliptra_ss_usb_hs_dev_err_pid_check_test +usb_err_no_sof_before_recovery
```

## Where the detail lives

The RTL derivation of the 16 `pie_errortype` codes, the verified SVT VIP
exception field model, the list of codes that were removed from collection as
unreachable, and the reason the corrupted transfer is expected to fail are all
documented once in **`docs/CaliptraSSUSBErrorInjection.md`**. This family of
nine tests shares all of it; only the table above is specific to this suite.

Per-file detail:

- sequence header - why this particular bin needs this particular stimulus
- `caliptra_ss_usb_err_inject_base_sequence.svh` - shared helpers and the
  full code legend
- firmware `.c` / `libs/usb/usb_err_inject_fw_common.h` - the endpoint
  arming policy

<!-- File contains AI-generated response based on internal company sources -->
