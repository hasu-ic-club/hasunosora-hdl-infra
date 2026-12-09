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
// FILE NAME: hs_arith_binary_gray_cvt.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.1
// VERSION DESCRIPTION: Stable Release Edition, lint fix
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/26     First Edition
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//                                        Use prefix reduce XOR instead of
//                                        using cvt_buffer tree
//-------------------------------------------------------------------------
// PURPOSE: Combinational binary-Gray converter (forward/reverse)
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// REVERSE             bool_e      TRUE means Gray to binary   BOOL_FALSE
//                                 FALSE means binary to Gray
// WIDTH               2-32        Data width                  8
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Combinational binary-Gray converter (forward/reverse)
module hs_arith_binary_gray_cvt
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter bool_e REVERSE = BOOL_FALSE,
    parameter int    WIDTH   = 8
)
(
    input  logic [WIDTH - 1:0] din,
    output logic [WIDTH - 1:0] dout
);

`GENERATE_START
if (REVERSE == BOOL_FALSE) begin : g_bin_gray_cvt
    assign dout                  = din ^ (din >> 1);
end : g_bin_gray_cvt
else begin : g_gray_bin_cvt
    genvar idx;

    for (idx = 0; idx < WIDTH; idx++) begin : g_rev_cvt_loop
        assign dout[idx] = ^din[WIDTH - 1:idx];
    end : g_rev_cvt_loop
end : g_gray_bin_cvt
`GENERATE_END

endmodule : hs_arith_binary_gray_cvt
