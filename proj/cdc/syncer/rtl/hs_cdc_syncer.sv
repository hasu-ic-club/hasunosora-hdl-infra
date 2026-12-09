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
// FILE NAME: hs_cdc_syncer.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/25     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Multi-stage asynchronous synchronizer (1-bit)
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// SYNC_STAGE          2-32        Series stage count of       2
//                                 the synchronizer
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Multi-stage asynchronous synchronizer (1-bit)
module hs_cdc_syncer
#(
    parameter int SYNC_STAGE = 2
)
(
    input  logic clk,
    input  logic aresetn,
    input  logic din,
    output logic dout
);

genvar idx;

`ASYNC_REG_HINT logic [SYNC_STAGE - 1:0] sync_ff;

`GENERATE_START
for (idx = 0; idx < SYNC_STAGE; idx++) begin : multi_stage_sync
    if (idx == 0) begin : first_stage
        always_ff @(posedge clk, negedge aresetn) begin
            if (!aresetn) sync_ff[idx] <= '0;
            else          sync_ff[idx] <= din;
        end
    end : first_stage
    else begin : other_stage
        always_ff @(posedge clk, negedge aresetn) begin
            if (!aresetn) sync_ff[idx] <= '0;
            else          sync_ff[idx] <= sync_ff[idx - 1];
        end
    end : other_stage
end : multi_stage_sync
`GENERATE_END

assign dout = sync_ff[SYNC_STAGE - 1];

endmodule : hs_cdc_syncer
