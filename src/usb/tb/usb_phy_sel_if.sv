// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// you may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Runtime DUT PHY interface selection. usb_base_test writes ulpi from the
// resolved usb_env_cfg.phy_if and then sets locked during build_phase at time
// zero. usb_top_tb requires locked before PHY lock and treats any later change
// as fatal.
interface usb_phy_sel_if;
  timeunit 1ns;
  timeprecision 1ps;

  logic ulpi = 1'b0;
  logic locked = 1'b0;

`ifdef FCOV
  // Regressions must exercise both PHY paths.
  covergroup phy_if_cg @(posedge locked);
    phy_if_cp: coverpoint ulpi {
      bins utmi = {1'b0};
      bins ulpi = {1'b1};
    }
  endgroup
  phy_if_cg phy_if_cov = new();
`endif
endinterface
