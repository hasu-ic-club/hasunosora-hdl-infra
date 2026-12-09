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
// FILE NAME: hs_unit_dff_ce_sclr_tb_wrap.sv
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
//  Simulation wrapper for hs_unit_dff_ce_sclr mapping DATA_WIDTH and hex
//  RESET_VAL vlogparams into DATA_TYPE and RESET_VALUE.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// DATA_WIDTH        >= 1        Packed vector width           8
// RESET_VAL         h<hex>      Hex reset value cast to DATA_TYPE "h0"
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_unit_dff_ce_sclr
module hs_unit_dff_ce_sclr_tb_wrap
import hs_tb_param_pkg::*;
#(
    parameter int                              DATA_WIDTH = 8,
    parameter logic [TB_HEX_FIELD_WIDTH - 1:0] RESET_VAL  = "h0"
)
(
    // Clock & reset
    input  logic                    clk,
    input  logic                    aresetn,

    // Synchronous clear & clock enable
    input  logic                    sclr,
    input  logic                    ce,

    // Data ports
    input  logic [DATA_WIDTH - 1:0] din,
    output logic [DATA_WIDTH - 1:0] dout,

    // Export cast reset value as a port because VPI localparam access varies across simulators
    output logic [DATA_WIDTH - 1:0] tb_reset_val
);

localparam logic [DATA_WIDTH - 1:0] RST_CAST = DATA_WIDTH'(tb_parse_hex(RESET_VAL));

if (!tb_is_valid_hex(RESET_VAL)) begin : invalid_reset_val
    initial $fatal(1, "Invalid hex string RESET_VAL=%0s", RESET_VAL);
end

// DUV
hs_unit_dff_ce_sclr #(
    .DATA_TYPE  (logic [DATA_WIDTH - 1:0]),
    .RESET_VALUE(RST_CAST                )
)
DUV (
    .clk    (clk    ),
    .aresetn(aresetn),
    .sclr   (sclr   ),
    .ce     (ce     ),
    .din    (din    ),
    .dout   (dout   )
);

assign tb_reset_val = RST_CAST;

endmodule : hs_unit_dff_ce_sclr_tb_wrap
