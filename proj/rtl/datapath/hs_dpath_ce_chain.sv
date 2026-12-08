//+FHDR------------------------------------------------------------------
// Copyright 2025-2026 Hasunosora IC Design Club
// SPDX-License-Identifier: Apache-2.0 WITH SHL-2.1
//
// Licensed under the Solderpad Hardware License v 2.1 (the "License");
// you may not use this file except in compliance with the License, or,
// at your option, the Apache License version 2.0.
// You may obtain a copy of the License at
// https://solderpad.org/licenses/SHL-2.1/
//-----------------------------------------------------------------------
// FILE NAME: hs_dpath_ce_chain.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: Stable Release Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/09       Inital version
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix the index out-of-range compile error
//-----------------------------------------------------------------------
// PURPOSE:
//  Paramaterized shift register (SFR) for CE chain
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE         DESCRIPTION            DEFAULT VALUE
//-----------------------------------------------------------------------
// LATENCY           1:4294967295  The data latency from  1
//                                 input to output
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Paramaterized shift register (SFR) for CE chain
module hs_dpath_ce_chain
#(
    parameter int LATENCY = 1
)
(
    // Clock & reset
    input  logic clk,
    input  logic aresetn,

    // Input
    input  logic ce,

    // Output
    output logic ce_out  [LATENCY + 1]  // [0] = CE in, [1:LATENCY] = CE chain tapped output
);

genvar idx;
logic  ce_of_tap_sfr [LATENCY];
logic  ce_tap        [LATENCY];

`GENERATE_START
for (idx = 0; idx < LATENCY; idx++) begin : ce_tap_sfr
    assign ce_of_tap_sfr[idx] = 1'b1;
end : ce_tap_sfr
`GENERATE_END

hs_dpath_sfr_ce_tap #(
    .RESET_VALUE(1'b0   ),
    .LATENCY    (LATENCY),
    .DATA_TYPE  (logic  )
)
ce_chain_sfr_inst (
    .clk    (clk          ),
    .aresetn(aresetn      ),
    .ce     (ce_of_tap_sfr),
    .din    (ce           ),
    .dout   (ce_tap       )
);

assign ce_out[0] = ce;

`GENERATE_START
for (idx = 1; idx <= LATENCY; idx++) begin : ce_tap_out
    assign ce_out[idx] = ce_tap[idx - 1];
end : ce_tap_out
`GENERATE_END

endmodule : hs_dpath_ce_chain
