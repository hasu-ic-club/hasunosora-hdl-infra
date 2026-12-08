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
// FILE NAME: hs_mem_sdpram_2clk.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: Stable Release Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/09       Initial version
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix the address width out-of-range
//                                          when DATA_DEPTH = 1
//-----------------------------------------------------------------------
// PURPOSE:
//  Dual clock simple dual-port RAM (1W/1R) w/ Latency = 1
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE         DESCRIPTION            DEFAULT VALUE
//-----------------------------------------------------------------------
// DATA_TYPE         type          Item type in RAM       logic[7:0]
// DATA_DEPTH        1 - 1048576   RAM depth              16
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Dual clock simple dual-port RAM (1W/1R) w/ Latency = 1
module hs_mem_sdpram_2clk
import hs_math_basic_pkg::ceil_to_nxt_pow2;
#(
    parameter  type DATA_TYPE  = logic[7:0],
    parameter  int  DATA_DEPTH = 16,

    `LP_MODULE int  ADDR_WIDTH = (DATA_DEPTH <= 1) ? 1 : $clog2(DATA_DEPTH)
)
(
    // Clock (the RAM has not reset)
    input  logic                        wclk,
    input  logic                        rclk,

    // Write port
    input  logic     [ADDR_WIDTH - 1:0] waddr,
    input  DATA_TYPE                    wdata,
    input  logic                        wen,

    // Read port
    input  logic     [ADDR_WIDTH -1:0]  raddr,
    input  logic                        ren,
    output DATA_TYPE                    rdata
);


localparam int DATA_DEPTH_REAL                   = ceil_to_nxt_pow2(DATA_DEPTH);

DATA_TYPE      ram             [DATA_DEPTH_REAL];

always_ff @(posedge wclk) begin : write_port
    if (wen) begin
        ram[waddr] <= wdata;
    end
end : write_port

always_ff @(posedge rclk) begin : read_port
    if (ren) begin
        rdata <= ram[raddr];
    end
end : read_port

endmodule : hs_mem_sdpram_2clk

