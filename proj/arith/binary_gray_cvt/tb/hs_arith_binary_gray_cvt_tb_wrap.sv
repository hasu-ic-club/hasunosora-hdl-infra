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
// FILE NAME: hs_arith_binary_gray_cvt_tb_wrap.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: First Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 1.0        O. Tsusaki    2026/12/09    First Edition
//-----------------------------------------------------------------------
// PURPOSE:
//  Simulation wrapper for hs_arith_binary_gray_cvt mapping integer
//  REVERSE vlogparam into bool_e.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// REVERSE           0, 1        0: bin->Gray, 1: Gray->bin    0
// WIDTH             >= 2        Bit width of din/dout         8
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_arith_binary_gray_cvt
module hs_arith_binary_gray_cvt_tb_wrap
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter int REVERSE = 0,
    parameter int WIDTH   = 8
)
(
    input  logic [WIDTH - 1:0] din,
    output logic [WIDTH - 1:0] dout,

    // Export mode flag as a port because VPI localparam access varies across simulators
    output logic               tb_reverse
);

localparam bool_e REV_CAST = (REVERSE != 0) ? BOOL_TRUE : BOOL_FALSE;

// DUV
hs_arith_binary_gray_cvt #(
    .REVERSE(REV_CAST),
    .WIDTH  (WIDTH   )
)
DUV (
    .din (din ),
    .dout(dout)
);

assign tb_reverse = (REVERSE != 0) ? 1'b1 : 1'b0;

endmodule : hs_arith_binary_gray_cvt_tb_wrap
