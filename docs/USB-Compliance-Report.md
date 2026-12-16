# USB Compliance Report

This report summarizes four high-speed test runs from December 15, 2026, using
USB 3 Gen X Command Verifier (GuiCV 5.1.2.0). The Chapter 9 suite was run on the
hub and on two downstream devices (Dev0 and Dev1). The Hub Tests suite was run
separately on the hub.

## Run summary

| Suite | Device under test | Verifier result | Entries marked passed | Failed | Aborts | Warnings |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Chapter 9 Tests | Hub | Passed | 36 | 0 | 0 | 6 |
| Chapter 9 Tests | Dev0 | Passed | 36 | 0 | 0 | 6 |
| Chapter 9 Tests | Dev1 | Passed | 36 | 0 | 0 | 6 |
| Hub Tests | Hub | Passed | 36 | 0 | 0 | 0 |

The verifier marked all four suites **Passed**, with zero failures and aborts.

## Chapter 9 Tests

The Chapter 9 runs recorded the same 36 entries per device. The table groups
entries by test identifier and preserves the verifier's reported verdicts.

| Test | Variants in each run | Entries per device | Hub | Dev0 | Dev1 |
| --- | --- | ---: | --- | --- | --- |
| TD 9.1 Device Descriptor | Default, addressed, configured | 3 | Passed | Passed | Passed |
| TD 9.2 Configuration Descriptor | Default, addressed, configured | 3 | Passed | Passed | Passed |
| TD 9.3 Interface Association Descriptor | Configuration 0 (three entries) | 3 | Passed | Passed | Passed |
| TD 9.4 Interface Descriptor | Default, addressed, configured; other-speed descriptor in addressed and configured states | 5 | Passed | Passed | Passed |
| TD 9.5 Endpoint Descriptor | Default, addressed, configured; other-speed descriptor in addressed and configured states | 5 | Passed | Passed | Passed |
| TD 9.7 BOS Descriptor | Default, addressed, configured | 3 | Passed | Passed | Passed |
| TD 9.9 Halt Endpoint | Configuration 0 | 1 | Passed | Passed | Passed |
| TD 9.12 Remote Wakeup | Enabled and disabled | 2 | Passed | Passed | Passed |
| TD 9.13 SetConfiguration | Configuration 0 | 1 | Passed | Passed | Passed |
| TD 9.14 Suspend/Resume | Configuration 0 | 1 | Passed | Passed | Passed |
| TD 9.16 Enumeration | 150 iterations | 1 | Passed | Passed | Passed |
| TD 9.17 Other Speed Configuration | Addressed and configured | 2 | Passed | Passed | Passed |
| TD 9.18 Device Qualifier Descriptor | Addressed and configured | 2 | Passed | Passed | Passed |
| TD 9.21 L1 Suspend/Resume | Configuration 0 | 1 | Passed | Passed | Passed |
| TD 9.30 Configuration Summary Descriptor | Default, addressed, configured | 3 | Passed | Passed | Passed |

## Hub Tests

| Hub test | Entries per port | Port 1 verifier result | Port 2 verifier result |
| --- | ---: | --- | --- |
| Global Suspend and Remote Wakeup | 2 | Passed | Passed |
| Port Remote Wakeup | 2 | Passed | Passed |
| Global Suspend and Ignore Connect | 1 | Passed | Passed |
| Port Reset Suspended Port | 1 | Passed | Passed |
| Port Resume | 1 | Passed | Passed |
| Port Reset Device Connected | 1 | Passed | Passed |
| Global Suspend and Unacknowledged Connect Remote Wakeup | 1 | Passed | Passed |
| Port Power On & Off | 1 | Passed | Passed |
| Global Suspend and Disconnect Device | 1 | Passed | Passed |
| Port Hot Plug | 1 | Passed | Passed |
| Port Disable The Enabled Port | 1 | Passed | Passed |
| Port Detach Device Enabled | 1 | Passed | Passed |
| Global Suspend and Connect Device | 1 | Passed | Passed |
| Port Power Off Suspend Port | 1 | Passed | Passed |
| Port Detach Device Suspended | 1 | Passed | Passed |
| Global Suspend and Ignore Disconnect | 1 | Passed | Passed |

**Total: 36 entries (18 per port).**

## Downloadable reports

| PDF report | Summary page |
| --- | ---: |
| [Chapter 9 Tests — Hub (redacted PDF)](USB-Compliance-Report-files/Chapter-9-USB2-Hub-redacted.pdf) | 13 |
| [Chapter 9 Tests — Dev0 (redacted PDF)](USB-Compliance-Report-files/Chapter-9-USB2-Dev0-redacted.pdf) | 207 |
| [Chapter 9 Tests — Dev1 (redacted PDF)](USB-Compliance-Report-files/Chapter-9-USB2-Dev1-redacted.pdf) | 207 |
| [Hub Tests (redacted PDF)](USB-Compliance-Report-files/Hub-Tests-USB2-redacted.pdf) | 6 |
