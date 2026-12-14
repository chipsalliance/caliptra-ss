# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
# Per-test makefile fragment, included by tools/scripts/Makefile only when
# TESTNAME matches this folder. It carries the checker-enable plusargs that own
# this test's verdict, so they cannot leak into any other test.

VCS_SIM_OPTS += +usb_frametoggle_check=1
VCS_SIM_OPTS += +usb_frametoggle_period_us=125
