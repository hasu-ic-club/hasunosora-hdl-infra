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
// FILE NAME: hs_arith_dual_in_uminimize.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.1
// VERSION DESCRIPTION: Stable Release Edition, lint fix
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/9      First Edition
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//-------------------------------------------------------------------------
// PURPOSE: Get the value and index of minimum (unsigned) item from 2 inputs
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE          DESCRIPTION                  DEFAULT VALUE
// DATA_WIDTH          1-128          Bit width of data to compare 32
// ENABLE_AUX_PATH     bool_e         Enable/disable auxiliary     hs_ifr_misc_typedefs_pkg::BOOL_TRUE
//                                    data input
// AUX_DATA_TYPE       type           Data type in auxiliary path  logic
//                                    (When disabled, set to 'logic')
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Get the value and index of minimum (unsigned) item from 2 inputs
module hs_arith_dual_in_uminimize
    import hs_ifr_misc_typedefs_pkg::bool_e;
#(
    parameter int    DATA_WIDTH      = 32,
    parameter bool_e ENABLE_AUX_PATH = hs_ifr_misc_typedefs_pkg::BOOL_TRUE,
    parameter type   AUX_DATA_TYPE   = logic
)
(
    // Data input
    input  logic         [DATA_WIDTH - 1:0] din0,
    input  logic         [DATA_WIDTH - 1:0] din1,

    // Data valid flag
    input  logic                            din0_valid,
    input  logic                            din1_valid,

    // Auxiliary data input
    input  AUX_DATA_TYPE                    aux_din0,
    input  AUX_DATA_TYPE                    aux_din1,

    // Minimal output
    output logic         [DATA_WIDTH - 1:0] minimal_value,
    output AUX_DATA_TYPE                    minimal_aux_data,
    output logic                            minimal_index,
    output logic                            minimal_valid
);

logic [1:0] valid_packed;
logic       comparator;
logic       sel;

assign valid_packed     = {din1_valid, din0_valid};
assign minimal_valid    = |valid_packed;
assign comparator       = din1 < din0;

always_comb begin : minimize
    unique case (valid_packed)
        2'b00: sel = 1'd0;
        2'b01: sel = 1'd0;
        2'b10: sel = 1'd1;
        2'b11: sel = comparator;
    endcase
end : minimize

assign minimal_index    = sel;
assign minimal_value    = sel ? din1 : din0;

`GENERATE_START
if (ENABLE_AUX_PATH == hs_ifr_misc_typedefs_pkg::BOOL_TRUE) begin : g_enable_aux_path
assign minimal_aux_data = sel ? aux_din1 : aux_din0;
end : g_enable_aux_path
else begin : g_disable_aux_path
assign minimal_aux_data = '0;
end : g_disable_aux_path
`GENERATE_END

endmodule : hs_arith_dual_in_uminimize
