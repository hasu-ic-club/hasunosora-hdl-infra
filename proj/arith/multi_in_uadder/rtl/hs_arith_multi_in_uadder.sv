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
// RELEASE VERSION: 1.1
// VERSION DESCRIPTION: Stable Release Edition, lint fix
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/9      First Edition
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix data lost problem, X problem
//                                          when INPUT_NUM is not a power of 2
//                                        - Fix the width estimation overflow
//                                          when data width >= 32-bit
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//                                        Use local signal in generate loop
//                                        instead of using global 2D-array signal.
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


localparam int ADD2_LEVEL       = $clog2(INPUT_NUM);
localparam int INPUT_NUM_UPCEIL = 2 ** ADD2_LEVEL;

genvar         lvl, index;

`GENERATE_START
for (lvl = 0; lvl <= ADD2_LEVEL; lvl++) begin : g_adder_levels
    localparam int STAGE_WIDTH = INPUT_NUM_UPCEIL >> lvl;
    logic [OUTPUT_WIDTH - 1:0] stage [STAGE_WIDTH];

    if (lvl == 0) begin : g_stage_in
        for (index = 0; index < INPUT_NUM_UPCEIL; index++) begin : g_adder_inputs
            if (index < INPUT_NUM) begin : g_adder_input_in_range
                assign stage[index] = OUTPUT_WIDTH'(din[index]);
            end : g_adder_input_in_range
            else begin : g_adder_input_padding
                assign stage[index] = 'd0;
            end : g_adder_input_padding
        end : g_adder_inputs
    end : g_stage_in
    else begin : g_stage_add
        for (index = 0; index < STAGE_WIDTH; index++) begin : g_adder
            assign stage[index] = g_adder_levels[lvl - 1].stage[index] +
                g_adder_levels[lvl - 1].stage[index + STAGE_WIDTH];
        end : g_adder
    end : g_stage_add
end : g_adder_levels
`GENERATE_END

assign dout = g_adder_levels[ADD2_LEVEL].stage[0];

endmodule : hs_arith_multi_in_uadder
