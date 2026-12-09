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
// FILE NAME: hs_unit_dff_noreset_ce_tb_wrap.sv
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
//  Simulation wrapper for hs_unit_dff_noreset_ce mapping integer
//  DATA_WIDTH into DATA_TYPE.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// DATA_WIDTH        >= 1        Packed vector width           8
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_unit_dff_noreset_ce
module hs_unit_dff_noreset_ce_tb_wrap
#(
    parameter int DATA_WIDTH = 8
)
(
    // Clock & clock enable
    input  logic                    clk,
    input  logic                    ce,

    // Data ports
    input  logic [DATA_WIDTH - 1:0] din,
    output logic [DATA_WIDTH - 1:0] dout
);

// DUV
hs_unit_dff_noreset_ce #(
    .DATA_TYPE(logic [DATA_WIDTH - 1:0])
)
DUV (
    .clk (clk ),
    .ce  (ce  ),
    .din (din ),
    .dout(dout)
);

endmodule : hs_unit_dff_noreset_ce_tb_wrap
