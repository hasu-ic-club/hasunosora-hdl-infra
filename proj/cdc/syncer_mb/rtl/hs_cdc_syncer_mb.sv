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
// FILE NAME: hs_cdc_syncer_mb.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/27     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Multi-bit multi-stage asynchronous synchronizer
//   NOTE: It is danguous that use this module to pass ANY multi-bit signal
//         directly. This module should be used only for Gray encoded signals
//         in asynchronous FIFO or asynchronous counters.
//         Please consider to use FIFO or 2-phase handshake module for
//         any other signals who need to cross clock domain
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// SYNC_STAGE          2-32        Series stage count of the   2
//                                 synchronizer
// WIDTH               1-32        Width of data               8
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Multi-bit multi-stage asynchronous synchronizer
module hs_cdc_syncer_mb
#(
    parameter int SYNC_STAGE = 2,
    parameter int WIDTH      = 8
)
(
    input  logic               clk,
    input  logic               aresetn,
    input  logic [WIDTH - 1:0] din,
    output logic [WIDTH - 1:0] dout
);

genvar idx;

`GENERATE_START
for (idx = 0; idx < WIDTH; idx++) begin : cdc_vector
    hs_cdc_syncer #(
        .SYNC_STAGE(SYNC_STAGE)
    )
    cdc_inst
    (
        .clk    (clk      ),
        .aresetn(aresetn  ),
        .din    (din[idx] ),
        .dout   (dout[idx])
    );
end : cdc_vector
`GENERATE_END

endmodule : hs_cdc_syncer_mb
