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
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/26     First Edition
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
if (REVERSE == BOOL_FALSE) begin : bin_gray_cvt
    assign dout = din ^ (din >> 1);
end : bin_gray_cvt
else begin : gray_bin_cvt
    genvar idx;
    
    logic [WIDTH - 1:0] cvt_buffer;
    
    assign cvt_buffer[WIDTH - 1] = din[WIDTH - 1];
    
    for (idx = WIDTH - 2; idx >= 0; idx--) begin : rev_cvt_loop
        assign cvt_buffer[idx] = cvt_buffer[idx + 1] ^ din[idx];
    end : rev_cvt_loop
    
    assign dout = cvt_buffer;
end : gray_bin_cvt
`GENERATE_END

endmodule : hs_arith_binary_gray_cvt