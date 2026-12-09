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
// FILE NAME: hs_unit_sedge_det_tb_wrap.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: First Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 1.0        O. Tsusaki    2026/12/08    First Edition
//-----------------------------------------------------------------------
// PURPOSE:
//  Simulation wrapper for hs_unit_sedge_det translating integer
//  vlogparams into edge_e and logic RESET_VALUE parameters.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                      DEFAULT VALUE
// EDGE_MODE         0, 1, 2     0: posedge, 1: negedge, 2: both  0
// RESET_VAL         0, 1        Initial delayed signal value     0
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_unit_sedge_det
module hs_unit_sedge_det_tb_wrap
import hs_ifr_misc_typedefs_pkg::*;
#(
    `LP_MODULE int   MODE_POSEDGE = 0,
    `LP_MODULE int   MODE_NEGEDGE = 1,
    `LP_MODULE int   MODE_BOTH    = 2,

    parameter  int   EDGE_MODE    = MODE_POSEDGE,
    parameter  logic RESET_VAL    = 1'b0
)
(
    // Clock & reset
    input  logic       clk,
    input  logic       aresetn,

    // Signal input and detected edge output
    input  logic       signal_in,
    output logic       edge_dete,

    // Export cast configuration as ports because VPI localparam access varies across simulators
    output logic [1:0] tb_edge_mode,
    output logic       tb_reset_val
);

// Map integer EDGE_MODE into edge_e and fail loudly on out-of-range values
localparam edge_e EDGE_CAST = (EDGE_MODE == MODE_POSEDGE) ? EDGE_POSEDGE :
                              (EDGE_MODE == MODE_NEGEDGE) ? EDGE_NEGEDGE :
                                                            EDGE_BOTH;

if (EDGE_MODE != MODE_POSEDGE && EDGE_MODE != MODE_NEGEDGE && EDGE_MODE != MODE_BOTH) begin : invalid_edge_mode
    initial $fatal(1, "Invalid EDGE_MODE=%0d (expected 0, 1, or 2)", EDGE_MODE);
end

// DUV
hs_unit_sedge_det #(
    .EDGE       (EDGE_CAST),
    .RESET_VALUE(RESET_VAL)
)
DUV (
    .clk      (clk      ),
    .aresetn  (aresetn  ),
    .signal_in(signal_in),
    .edge_dete(edge_dete)
);

assign tb_edge_mode = 2'(EDGE_MODE);
assign tb_reset_val = RESET_VAL;

endmodule : hs_unit_sedge_det_tb_wrap
