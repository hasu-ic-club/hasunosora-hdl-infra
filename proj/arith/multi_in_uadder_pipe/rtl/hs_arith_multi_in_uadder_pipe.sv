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
// FILE NAME: rtl/arithmetic/hs_arith_multi_in_uadder_pipe.sv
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
//                                        - Fix the width estimation overflow
//                                          when data width >= 32-bit
//                                        - Fix the index out-of-range compile error
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//                                        Use local signal in generate loop
//                                        instead of using global 2D-array signal.
//-------------------------------------------------------------------------
// PURPOSE: Pipelined multiple input unsigned adder
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME        RANGE           DESCRIPTION                 DEFAULT VALUE
// DATA_WIDTH            1-4096          Bit width of data           1
// INPUT_NUM             2-128           Number of input ports       16
// PIPE_INSERT_INTERVAL  1-16            Pipeling register slice     1
//                                       insert interval
// INPUT_REGISTER        bool_e          Enable input register slice hs_ifr_misc_typedefs_pkg::BOOL_FALSE
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Pipelined multiple input unsigned adder
module hs_arith_multi_in_uadder_pipe
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter  int    DATA_WIDTH           = 8,
    parameter  int    INPUT_NUM            = 16,
    parameter  int    PIPE_INSERT_INTERVAL = 1,
    parameter  bool_e EN_INPUT_REG         = hs_ifr_misc_typedefs_pkg::BOOL_FALSE,
    `LP_MODULE int    OUTPUT_WIDTH         = DATA_WIDTH + $clog2(INPUT_NUM)
)
(
    // Clock & reset
    input  logic                      clk,
    input  logic                      aresetn,

    // Clock enable
    input  logic                      ce,

    // Data I/O
    input  logic [DATA_WIDTH - 1:0]   din     [INPUT_NUM],
    output logic [OUTPUT_WIDTH - 1:0] dout
);

typedef logic [OUTPUT_WIDTH - 1:0] result_t;

localparam int ADD2_LEVEL             = $clog2(INPUT_NUM);
localparam int REG_SLICE_LEVEL        = ADD2_LEVEL / PIPE_INSERT_INTERVAL + (EN_INPUT_REG == BOOL_TRUE ? 1 : 0);
localparam int INPUT_NUM_UPCEIL       = 2 ** ADD2_LEVEL;
localparam int CE_TAP_LENGTH          = REG_SLICE_LEVEL == 0 ? 1 : REG_SLICE_LEVEL;

genvar         lvl, index;

logic          ce_tap [CE_TAP_LENGTH];

// Clock enable chain
`GENERATE_START
if (REG_SLICE_LEVEL == 0) begin : g_no_ce_needed
    assign ce_tap[0] = 1'b0;
end : g_no_ce_needed
else if (REG_SLICE_LEVEL == 1) begin : g_no_ce_chain_needed
    assign ce_tap[0] = ce;
end : g_no_ce_chain_needed
else begin : g_ce_chain_config
    hs_dpath_ce_chain
    #(
        .LATENCY(REG_SLICE_LEVEL - 1)
    )
    ce_adder_inst
    (
        .clk    (clk    ),
        .aresetn(aresetn),
        .ce     (ce     ),
        .ce_out (ce_tap )
    );
end : g_ce_chain_config
`GENERATE_END

// Input register
`GENERATE_START
for (lvl = 0; lvl <= ADD2_LEVEL; lvl++) begin : g_adder_levels
    localparam int STAGE_WIDTH = INPUT_NUM_UPCEIL >> lvl;
    logic [OUTPUT_WIDTH - 1:0] stage [STAGE_WIDTH];

    if (lvl == 0) begin : g_stage_in
        for (index = 0; index < INPUT_NUM_UPCEIL; index++) begin : g_adder_inputs
            if (index < INPUT_NUM) begin : g_adder_input_in_range
                if (EN_INPUT_REG == BOOL_TRUE) begin : g_adder_input_regslice
                    always_ff @(posedge clk) begin
                        if (ce_tap[0]) stage[index] <= OUTPUT_WIDTH'(din[index]);
                    end
                end : g_adder_input_regslice
                else begin : g_adder_input_noreg
                    assign stage[index] = OUTPUT_WIDTH'(din[index]);
                end : g_adder_input_noreg
            end : g_adder_input_in_range
            else begin : g_adder_input_padding
                assign stage[index] = 'd0;
            end : g_adder_input_padding
        end : g_adder_inputs
    end : g_stage_in
    else if ((lvl % PIPE_INSERT_INTERVAL) == 0) begin : g_stage_add_pipe
        for (index = 0; index < STAGE_WIDTH; index++) begin : g_adder_level_pipe
            localparam int CE_TAP_IDX = ((lvl - 1) / PIPE_INSERT_INTERVAL) + ((EN_INPUT_REG == BOOL_TRUE) ? 1 : 0);

            always_ff @(posedge clk) begin
                if (ce_tap[CE_TAP_IDX]) begin
                    // When we enabled the input register, the CE of the first adder level must be
                    // shift by one clock cycle to ensure the correct result.
                    stage[index] <= g_adder_levels[lvl - 1].stage[index] +
                        g_adder_levels[lvl - 1].stage[index + STAGE_WIDTH];
                end
            end
        end : g_adder_level_pipe
    end : g_stage_add_pipe
    else begin : g_stage_add
        for (index = 0; index < STAGE_WIDTH; index++) begin : g_adder_level_no_pipe
            assign stage[index] = g_adder_levels[lvl - 1].stage[index] +
                g_adder_levels[lvl - 1].stage[index + STAGE_WIDTH];
        end : g_adder_level_no_pipe
    end : g_stage_add
end : g_adder_levels

`GENERATE_END

assign dout = g_adder_levels[ADD2_LEVEL].stage[0];

endmodule : hs_arith_multi_in_uadder_pipe
