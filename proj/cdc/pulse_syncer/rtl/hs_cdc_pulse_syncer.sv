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
// FILE NAME: hs_cdc_pulse_syncer.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.0
// VERSION DESCRIPTION: Stable release edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/26     First Edition
// 0.1a1      O. Tsusaki    2026/4/25     Fix the overload detector logic
// 1.0        O. Tsusaki    2026/12/7     Stable release edition
//                                        - Fix the pulse lost problem during
//                                          EN_FEEDBACK = TRUE and overload
//-------------------------------------------------------------------------
// PURPOSE: Robust clock domain cross synchronizer for pulse signals
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME  RANGE           DESCRIPTION                   DEFAULT VALUE
// ACTIVE_LEVEL    level_e         Active pulse level to send    LEVEL_HIGH
//                 (Only HIGH/LOW)
// EN_FEEDBACK     bool_e          Enable feedback path to avoid BOOL_ENABLE
//                                 pulse overload
// SYNC_STAGE      2-32            Series stage count of the     2
//                                 synchronizer
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Robust clock domain cross synchronizer for pulse signals
module hs_cdc_pulse_syncer
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter level_e ACTIVE_LEVEL = LEVEL_HIGH,
    parameter bool_e  EN_FEEDBACK  = BOOL_TRUE,
    parameter int     SYNC_STAGE   = 2
)
(
    // Source side
    input  logic src_clk,
    input  logic src_aresetn,
    input  logic pulse_in,
    input  logic overload_sclr,
    output logic fb_overload,

    // Destination side
    input  logic dst_clk,
    input  logic dst_aresetn,
    output logic pulse_out
);

logic expected_pulse;
logic pulse_valid;

logic pulse_lvl;
logic pulse_lvl_synced_dst;
logic pulse_lvl_fb_synced_src;
logic src_dst_lvl_equal;

logic dst_pulse_lvl;

// Expected pulse level
`GENERATE_START
if (ACTIVE_LEVEL == LEVEL_HIGH) begin : exp_lvl_high
    assign expected_pulse          = 1'b1;
end : exp_lvl_high
else begin : exp_lvl_low
    assign expected_pulse          = 1'b0;
end : exp_lvl_low
`GENERATE_END

assign pulse_valid       = (pulse_in == expected_pulse);

// Pulse to level changed
`GENERATE_START
// Fix (v1.0): With EN_FEEDBACK enabled, a subsequent overloaded pulse
// may overwrite pulse_lvl before the previous pulse is captured by
// the slower destination clock domain, causing pulse loss and
// breaking overload detection.
if (EN_FEEDBACK == BOOL_TRUE) begin : pulse_lvl_dff_fb
logic pulse_lvl_dff_ce;

assign pulse_lvl_dff_ce  = pulse_valid & (pulse_lvl_fb_synced_src == pulse_lvl);

hs_unit_dff_ce #(
    .RESET_VALUE(1'b0 ),
    .DATA_TYPE  (logic)
)
pulse_lvl_dff_inst (
    .clk    (src_clk         ),
    .aresetn(src_aresetn     ),
    .ce     (pulse_lvl_dff_ce),
    .din    (~pulse_lvl      ),
    .dout   (pulse_lvl       )
);  
end : pulse_lvl_dff_fb
else begin : pulse_lvl_dff_non_fb
hs_unit_dff_ce #(
    .RESET_VALUE(1'b0 ),
    .DATA_TYPE  (logic)
)
pulse_lvl_dff_inst (
    .clk    (src_clk    ),
    .aresetn(src_aresetn),
    .ce     (pulse_valid),
    .din    (~pulse_lvl ),
    .dout   (pulse_lvl  )
);
end : pulse_lvl_dff_non_fb
`GENERATE_END

// Level changed monitor
hs_unit_dff #(
    .RESET_VALUE(1'b0 ),
    .DATA_TYPE  (logic)
)
dst_pulse_lvl_dff_inst (
    .clk    (dst_clk             ),
    .aresetn(dst_aresetn         ),
    .din    (pulse_lvl_synced_dst),
    .dout   (dst_pulse_lvl       )
);

// Overload detector (only valid when feedback enabled)
`GENERATE_START
if (EN_FEEDBACK == BOOL_TRUE) begin : en_fb_ovld_det
    assign src_dst_lvl_equal       = pulse_valid && (pulse_lvl_fb_synced_src != pulse_lvl);
end : en_fb_ovld_det
else begin : no_ovld_det
    assign src_dst_lvl_equal       = 1'b0;
end : no_ovld_det
`GENERATE_END

hs_unit_dff_ce_sclr #(
    .RESET_VALUE(1'b0 ),
    .DATA_TYPE  (logic)
)
overload_dff_inst (
    .clk    (src_clk          ),
    .aresetn(src_aresetn      ),
    .sclr   (overload_sclr    ),
    .ce     (src_dst_lvl_equal),
    .din    (1'b1             ),
    .dout   (fb_overload      )
);

// Output pulse generate
`GENERATE_START
if (ACTIVE_LEVEL == LEVEL_HIGH) begin : act_lvl_high
    assign pulse_out               = dst_pulse_lvl ^ pulse_lvl_synced_dst;
end : act_lvl_high
else begin : act_lvl_low
    assign pulse_out               = !(dst_pulse_lvl ^ pulse_lvl_synced_dst);
end : act_lvl_low
`GENERATE_END

// Cross domain
hs_cdc_syncer #(
    .SYNC_STAGE(SYNC_STAGE)
)
pulse_lvl_cvt_syncer_inst (
    .clk    (dst_clk             ),
    .aresetn(dst_aresetn         ),
    .din    (pulse_lvl           ),
    .dout   (pulse_lvl_synced_dst)
);

`GENERATE_START
if (EN_FEEDBACK == BOOL_TRUE) begin : en_feedback_cdc
    hs_cdc_syncer #(
        .SYNC_STAGE(SYNC_STAGE)
    )
    feedback_syncer_inst (
        .clk    (src_clk                ),
        .aresetn(src_aresetn            ),
        .din    (pulse_lvl_synced_dst   ),
        .dout   (pulse_lvl_fb_synced_src)
    );
end : en_feedback_cdc
else begin : no_feedback_cdc
    assign pulse_lvl_fb_synced_src = '0;
end : no_feedback_cdc
`GENERATE_END

endmodule : hs_cdc_pulse_syncer
