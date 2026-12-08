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
// FILE NAME: hs_unit_dff_noreset_ce.sv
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
// PURPOSE: Paramaterized D-flip flop register (DFF) w/o Reset but w/ CE
//   This module has generic type in/out, that can compatible with
// different data types.
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION            DEFAULT VALUE
// DATA_TYPE         Type        The I/O data type      logic
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Paramaterized D-flip flop register (DFF) w/o Reset but w/ CE
module hs_unit_dff_noreset_ce
#(
    parameter type DATA_TYPE = logic
)
(
    input  logic     clk,
    input  logic     ce,
    input  DATA_TYPE din,
    output DATA_TYPE dout
);

DATA_TYPE dff;

always_ff @(posedge clk) begin : dff_reg
    if (ce) dff <= din;
end : dff_reg

assign dout = dff;

endmodule : hs_unit_dff_noreset_ce
