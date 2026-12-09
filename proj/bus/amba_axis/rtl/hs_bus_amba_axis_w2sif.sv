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
// FILE NAME: hs_bus_amba_axis_w2sif.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.0
// VERSION DESCRIPTION: Stable Release
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/10/2     First Edition
// 1.0        O. Tsusaki    2026/12/7     Stable Release
//                                        - Fix bit-width parameters.
//-------------------------------------------------------------------------
// PURPOSE: Wire to standard ARM AMBA AXI-Stream interface slave adapter
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// TDATA_WIDTH         1~16777216  Data width                  8
// TID_WIDTH           0~128       ID width                    1
// TDEST_WIDTH         0~128       Destination width           1
// TUSER_WIDTH         0~16777216  User field width            1
//-FHDR--------------------------------------------------------------------

// Wire to standard ARM AMBA AXI-Stream interface slave adapter
module hs_bus_amba_axis_w2sif
#(
    parameter int TDATA_WIDTH = 8,
    parameter int TID_WIDTH   = 1,
    parameter int TDEST_WIDTH = 1,
    parameter int TUSER_WIDTH = 1,
    parameter int TKEEP_WIDTH = (TDATA_WIDTH + 7) / 8,
    parameter int TSTRB_WIDTH = (TDATA_WIDTH + 7) / 8
)
(
    // Wire
    output                       logic                   m_axis_tvalid,
    input                        logic                   m_axis_tready,
    output                       logic [TDATA_WIDTH-1:0] m_axis_tdata,
    output                       logic [TSTRB_WIDTH-1:0] m_axis_tstrb,
    output                       logic [TKEEP_WIDTH-1:0] m_axis_tkeep,
    output                       logic                   m_axis_tlast,
    output                       logic [TID_WIDTH-1:0]   m_axis_tid,
    output                       logic [TDEST_WIDTH-1:0] m_axis_tdest,
    output                       logic [TUSER_WIDTH-1:0] m_axis_tuser,
    output                       logic                   m_axis_twakeup,

    // Interface
    hs_bus_amba_axis_if.slave                          s_axis_if
);

always_comb begin : axis_forward
    m_axis_tvalid    = s_axis_if.tvalid;
    s_axis_if.tready = m_axis_tready;
    m_axis_tdata     = s_axis_if.tdata;
    m_axis_tstrb     = s_axis_if.tstrb;
    m_axis_tkeep     = s_axis_if.tkeep;
    m_axis_tlast     = s_axis_if.tlast;
    m_axis_tid       = s_axis_if.tid;
    m_axis_tdest     = s_axis_if.tdest;
    m_axis_tuser     = s_axis_if.tuser;
    m_axis_twakeup   = s_axis_if.twakeup;
end : axis_forward

endmodule : hs_bus_amba_axis_w2sif
