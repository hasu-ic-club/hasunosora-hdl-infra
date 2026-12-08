//+FHDR--------------------------------------------------------------------
// Copyright 2025-2026 Hasunosora IC Design Club
// SPDX-License-Identifier: Apache-2.0 WITH SHL-2.1
//
// Licensed under the Solderpad Hardware License v 2.1 (the "License");
// you may not use this file except in compliance with the License, or,
// at your option, the Apache License version 2.0.
// You may obtain a copy of the License at
// https://solderpad.org/licenses/SHL-2.1/
//-------------------------------------------------------------------------
// FILE NAME: hs_arith_multi_in_uadder.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.0
// VERSION DESCRIPTION: Stable Release Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/9      First Edition
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix data lost problem, X problem 
//                                          when INPUT_NUM is not a power of 2
//                                        - Fix the width estimation overflow
//                                          when data width >= 32-bit
//-------------------------------------------------------------------------
// PURPOSE: Multiple input unsigned adder
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// DATA_WIDTH          1-4096      Bit width of data              1
// INPUT_NUM           2-128       Number of input ports          16
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Multiple input unsigned adder
module hs_arith_multi_in_uadder
#(
    parameter  int DATA_WIDTH     = 1,
    parameter  int INPUT_NUM      = 16,
    `LP_MODULE int OUTPUT_WIDTH   = DATA_WIDTH + $clog2(INPUT_NUM)
)
(
    input  logic [DATA_WIDTH - 1:0]   din  [INPUT_NUM],
    output logic [OUTPUT_WIDTH - 1:0] dout
);


localparam int                      ADD2_LEVEL                              = $clog2(INPUT_NUM);
localparam int                      INPUT_NUM_UPCEIL                        = 2 ** ADD2_LEVEL;

genvar                              lvl, index;

logic          [OUTPUT_WIDTH - 1:0] add2_result [ADD2_LEVEL + 1][INPUT_NUM_UPCEIL];

`GENERATE_START
for (index = 0; index < INPUT_NUM_UPCEIL; index++) begin : adder_inputs
    if (index < INPUT_NUM) begin : adder_input_in_range
        assign add2_result[0][index] = OUTPUT_WIDTH'(din[index]);
    end : adder_input_in_range
    else begin : adder_input_padding
        assign add2_result[0][index] = 'd0;
    end : adder_input_padding
end : adder_inputs

for (lvl = 0; lvl < ADD2_LEVEL; lvl++) begin : adder_levels
    for (index = 0; index < INPUT_NUM_UPCEIL / (2 ** (lvl + 1)); index++) begin : adder_level
        assign add2_result[lvl + 1][index] = add2_result[lvl][index] + add2_result[lvl][index + INPUT_NUM_UPCEIL / (2 ** (lvl + 1))];
    end : adder_level
end : adder_levels
`GENERATE_END

assign dout = add2_result[ADD2_LEVEL][0];

endmodule : hs_arith_multi_in_uadder