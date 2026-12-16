# OCP FIFO_007-009 focused tests

These entries reuse existing subsystem sequences and test firmware. They do
not modify design RTL, production firmware, or reset/removal tests.

| Testcase suffix (all prefixed `caliptra_ss_usb_ocp_`) | Checks |
| --- | --- |
| `fifo_image_size_short_payload` | Program 12 DWORDs, send 11, and start the Caliptra boundary consumer. Withhold the final DWORD for at least 200 us while checking no publication pulse, unchanged firmware state, Awaiting Image, no false Recovery Pending, and retained indices. Send the missing DWORD and require exact firmware content verification and Recovery Pending. Complete the existing five-case boundary campaign as the valid control. |
| `fifo_image_size_long_payload` | Attempt eight bytes against a four-byte image budget. Separately transfer and drain an exact four-byte image, then attempt an extra four bytes while the physical FIFO is empty. Require length-error STALL/code 03, unchanged command/index state, no packet-model commit, status clear and a legal subsequent read. Finally complete a valid full-capacity image with exact byte verification. |
| `fifo_full_nack` | Run the existing local full-FIFO scenario in isolation: runtime capacity discovery, explicit DATA NAK and PING NAK, no pre-drain acceptance or STALL, verified firmware drain, PING readiness and exactly-once retry of the same request, final exact data and EMPTY. |

FIFO_009 deliberately reuses `ocp_local_do_full_nak_ping_retry`; it does not
duplicate FIFO_013's automatic-retry sequence. FIFO_013 already checks continuous
push, observed NAK/retry, and complete payload reconstruction. The focused entry
isolates the full-capacity packet checks for focused execution and diagnosis.
These checks already exist in the default local campaign; this selection does
not claim new coverage beyond that campaign.

Full-capacity expectations follow the project's local FIFO contract, not the
OCP 8.2.5 reserved-slot ring requirement. See
[USB-OCP-FIFO-001](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#usb-ocp-fifo-001)
and [USB-PING-001](https://github.com/chipsalliance/usb2/blob/main/docs/USB2_uArch_Description.md#usb-ping-001).
FIFO_007's observation interval is a test bound, not a specified timeout policy.
The host actively resumes the missing bytes; this does not establish indefinite
waiting behavior or executable-image authentication.

FIFO_008 retains the existing strict length-error checks. The local campaign
previously exposed missing image-remainder STALL/code 03, tracked in
https://github.com/chipsalliance/usb2/issues/91, fixed by
https://github.com/chipsalliance/usb2/pull/129. A repeated NAK without the required
error is a failure, not an accepted alternate outcome. No failure is waived by
these entries. `FIFO_CASE_CHECKS_COMPLETE` records completion of attempted checks,
not a pass; require the final UVM verdict and process result as well.

## Running and validation

The YAML selectors use `+fifo_short_payload=1`, `+fifo_long_payload=1`, and
`+fifo_full_nack=1`. Keep the explicit `=1`: the documented
`run_caliptra_test.py` launcher forwards only `+NAME=VALUE` plusargs; bare flags
can silently select the default campaigns instead (issue #1553).

All three focused selections and the related default regressions passed with
USB revision `e20e220fceb6ad57c59a215dcb76e865b8896534` and package version 389.
Registered in L1 Directed/Strict, not in Promote.

| Selection | Run | UVM warnings/errors/fatals | Result |
| --- | --- | --- | --- |
| FIFO_007 short payload | `20261201.185741` | 0/0/0 | PASS; parser passed, process 0 |
| FIFO_008 long payload | `20261201.040755` | 2/0/0 | PASS; parser passed, process 0 |
| FIFO_009 full NAK | `20261201.051701` | 1/0/0 | PASS; parser passed, process 0 |
| Existing FIFO_013 automatic retry | `20261201.200838` | 0/0/0 | TESTCASE PASSED |
| Default boundaries | `20261201.211303` | 0/0/0 | TESTCASE PASSED |
| Default local behavior | `20261201.214742` | 1/0/0 | PASS; parser passed, process 0 |

All runs used seed 1. The default local run retains the existing USB-PING-001
near-full omission; it grants no coverage or liveness credit for that scenario.
FIFO_008 initially failed on the stale USB checkout `9a706d9f`; synchronizing to
the parent repository's already-pinned revision above and rebuilding resolved
the failure without changing RTL or relaxing checks. FIFO_007 was rerun on the
updated revision; its earlier pass is not used as current-revision evidence.
These historical runs used `ss_build` with bare selectors and verified focused
case markers; they do not validate forwarding of the corrected `=1` selectors
through `run_caliptra_test.py`.

From an initialized workspace, run the short case with a full build:

```sh
ss_build -tc caliptra_ss_usb_ocp_fifo_image_size_short_payload -to 8000000
```

Only after that build and simulation finish, and if no SystemVerilog has changed,
the other selections can reuse the compiled testbench sequentially:

```sh
ss_build -sb -tc caliptra_ss_usb_ocp_fifo_image_size_long_payload -to 8000000
ss_build -sb -tc caliptra_ss_usb_ocp_fifo_full_nack -to 8000000
```

Do not run builds or simulations concurrently against the shared output library.
Also regress the default boundary and local selections after a successful build;
their original stimulus remains selected when the new plusargs are absent.
