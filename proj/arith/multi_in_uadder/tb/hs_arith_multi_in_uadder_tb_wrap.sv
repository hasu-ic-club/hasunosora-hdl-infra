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
// FILE NAME: hs_arith_multi_in_uadder_tb_wrap.sv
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
//  Simulation wrapper for hs_arith_multi_in_uadder flattening the
//  unpacked din array into a packed vector for uniform VPI access.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// DATA_WIDTH        >= 1        Bit width per input lane      8
// INPUT_NUM         >= 2        Number of input lanes         4
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_arith_multi_in_uadder
module hs_arith_multi_in_uadder_tb_wrap
#(
    parameter  int DATA_WIDTH   = 8,
    parameter  int INPUT_NUM    = 4,
    `LP_MODULE int OUTPUT_WIDTH = DATA_WIDTH + $clog2(INPUT_NUM)
)
(
    input  logic [INPUT_NUM * DATA_WIDTH - 1:0] din_flat,
    output logic [OUTPUT_WIDTH - 1:0]           dout,

    // Export elaboration dimensions as ports for uniform VPI access
    output logic [31:0]                         tb_input_num,
    output logic [31:0]                         tb_data_width
);

logic [DATA_WIDTH - 1:0] din_unpacked [INPUT_NUM];

`GENERATE_START
for (genvar i = 0; i < INPUT_NUM; i++) begin : unpack_inputs
    assign din_unpacked[i] = din_flat[i * DATA_WIDTH +: DATA_WIDTH];
end : unpack_inputs
`GENERATE_END

// DUV
hs_arith_multi_in_uadder #(
    .DATA_WIDTH(DATA_WIDTH),
    .INPUT_NUM (INPUT_NUM )
)
DUV (
    .din (din_unpacked),
    .dout(dout        )
);

assign tb_input_num  = 32'(INPUT_NUM);
assign tb_data_width = 32'(DATA_WIDTH);

endmodule : hs_arith_multi_in_uadder_tb_wrap
