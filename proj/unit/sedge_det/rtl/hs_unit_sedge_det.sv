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
// FILE NAME: hs_unit_sedge_det.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.1
// VERSION DESCRIPTION: Stable Release Edition, lint fix
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/09       Initial version
// 1.0        O. Tsusaki    2026/12/7     Stable Release Version
//                                        - Add reset value parameter
//                                          to avoid mis-detection during
//                                          reset.
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//-----------------------------------------------------------------------
// PURPOSE:
//  Synchronized Edge Detector
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE         DESCRIPTION            DEFAULT VALUE
//-----------------------------------------------------------------------
// EDGE              edge_e        Which edge should be   hs_ifr_misc_typedefs_pkg::EDGE_POSEDGE
//                                 detected out
// RESET_VALUE       logic         External signal state  1'b0
//                                 during reset assert
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Synchronized Edge Detector
module hs_unit_sedge_det
    import hs_ifr_misc_typedefs_pkg::edge_e;
#(
    parameter edge_e EDGE        = hs_ifr_misc_typedefs_pkg::EDGE_POSEDGE,
    parameter logic  RESET_VALUE = 1'b0
)
(
    // Clock & reset
    input  logic clk,
    input  logic aresetn,

    // Signal input
    input  logic signal_in,

    // Edge output
    output logic edge_dete
);

logic sig_dly_1cycle;

hs_dpath_sfr #(
    .RESET_VALUE(RESET_VALUE),
    .LATENCY    (1          ),
    .DATA_TYPE  (logic      )
)
lat1_sfr_inst (
    .clk    (clk           ),
    .aresetn(aresetn       ),
    .din    (signal_in     ),
    .dout   (sig_dly_1cycle)
);

`GENERATE_START
if (EDGE == hs_ifr_misc_typedefs_pkg::EDGE_POSEDGE) begin : g_posedge_dete
    assign edge_dete = (~sig_dly_1cycle) & signal_in;
end : g_posedge_dete
else if (EDGE == hs_ifr_misc_typedefs_pkg::EDGE_NEGEDGE) begin : g_negedge_dete
    assign edge_dete = sig_dly_1cycle & (~signal_in);
end : g_negedge_dete
else begin : g_both_dete
    assign edge_dete = sig_dly_1cycle ^ signal_in;
end : g_both_dete
`GENERATE_END

endmodule : hs_unit_sedge_det
