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
// FILE NAME: hs_arith_multi_in_uminimize_tb_wrap.sv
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
//  Simulation wrapper for hs_arith_multi_in_uminimize flattening unpacked
//  array ports and optionally instantiating a packed struct AUX_DATA_TYPE
//  to exercise nested packed struct bundling inside the DUV.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// DATA_WIDTH        >= 1        Bit width per data lane       16
// INPUT_NUM         >= 2        Number of input lanes         4
// ENABLE_AUX_PATH   0, 1        0: disabled, 1: enabled       1
// AUX_WIDTH         >= 8        Auxiliary payload bit width   16
// AUX_IS_STRUCT     0, 1        0: packed vector, 1: struct   0
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_arith_multi_in_uminimize
module hs_arith_multi_in_uminimize_tb_wrap
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter  int DATA_WIDTH      = 16,
    parameter  int INPUT_NUM       = 4,
    parameter  int ENABLE_AUX_PATH = 1,
    parameter  int AUX_WIDTH       = 16,
    parameter  int AUX_IS_STRUCT   = 0,
    `LP_MODULE int INDEX_WIDTH     = $clog2(INPUT_NUM)
)
(
    input  logic [INPUT_NUM * DATA_WIDTH - 1:0] din_flat,
    input  logic [INPUT_NUM * AUX_WIDTH - 1:0]  aux_din_flat,
    input  logic [INPUT_NUM - 1:0]              valid_flat,

    output logic [DATA_WIDTH - 1:0]             minimal_value,
    output logic [AUX_WIDTH - 1:0]              minimal_aux_data,
    output logic [INDEX_WIDTH - 1:0]            minimal_index,
    output logic                                minimal_valid,

    // Export elaboration dimensions and configuration for uniform VPI access
    output logic [31:0]                         tb_input_num,
    output logic [31:0]                         tb_data_width,
    output logic [31:0]                         tb_aux_width,
    output logic                                tb_enable_aux
);

localparam bool_e AUX_EN_CAST = (ENABLE_AUX_PATH != 0) ? BOOL_TRUE : BOOL_FALSE;

typedef struct packed {
    logic [3:0]             tag;
    logic [AUX_WIDTH - 5:0] payload;
} min_aux_s;

logic [DATA_WIDTH - 1:0] din_unpacked   [INPUT_NUM];
logic                    valid_unpacked [INPUT_NUM];

`GENERATE_START
for (genvar i = 0; i < INPUT_NUM; i++) begin : unpack_common
    assign din_unpacked[i]   = din_flat[i * DATA_WIDTH +: DATA_WIDTH];
    assign valid_unpacked[i] = valid_flat[i];
end : unpack_common

if (AUX_IS_STRUCT != 0) begin : struct_aux_duv
    min_aux_s aux_unpacked [INPUT_NUM];
    min_aux_s aux_out_struct;

    for (genvar i = 0; i < INPUT_NUM; i++) begin : unpack_aux_struct
        assign aux_unpacked[i] = min_aux_s'(aux_din_flat[i * AUX_WIDTH +: AUX_WIDTH]);
    end : unpack_aux_struct

    // DUV (nested packed struct AUX_DATA_TYPE)
    hs_arith_multi_in_uminimize #(
        .DATA_WIDTH     (DATA_WIDTH ),
        .INPUT_NUM      (INPUT_NUM  ),
        .ENABLE_AUX_PATH(AUX_EN_CAST),
        .AUX_DATA_TYPE  (min_aux_s  )
    )
    DUV (
        .din             (din_unpacked  ),
        .aux_din         (aux_unpacked  ),
        .valid           (valid_unpacked),
        .minimal_value   (minimal_value ),
        .minimal_aux_data(aux_out_struct),
        .minimal_index   (minimal_index ),
        .minimal_valid   (minimal_valid )
    );

    assign minimal_aux_data = aux_out_struct;
end : struct_aux_duv
else begin : vec_aux_duv
    logic [AUX_WIDTH - 1:0] aux_unpacked [INPUT_NUM];

    for (genvar i = 0; i < INPUT_NUM; i++) begin : unpack_aux_vec
        assign aux_unpacked[i] = aux_din_flat[i * AUX_WIDTH +: AUX_WIDTH];
    end : unpack_aux_vec

    // DUV (packed vector AUX_DATA_TYPE)
    hs_arith_multi_in_uminimize #(
        .DATA_WIDTH     (DATA_WIDTH             ),
        .INPUT_NUM      (INPUT_NUM              ),
        .ENABLE_AUX_PATH(AUX_EN_CAST            ),
        .AUX_DATA_TYPE  (logic [AUX_WIDTH - 1:0])
    )
    DUV (
        .din             (din_unpacked    ),
        .aux_din         (aux_unpacked    ),
        .valid           (valid_unpacked  ),
        .minimal_value   (minimal_value   ),
        .minimal_aux_data(minimal_aux_data),
        .minimal_index   (minimal_index   ),
        .minimal_valid   (minimal_valid   )
    );
end : vec_aux_duv
`GENERATE_END

assign tb_input_num  = 32'(INPUT_NUM);
assign tb_data_width = 32'(DATA_WIDTH);
assign tb_aux_width  = 32'(AUX_WIDTH);
assign tb_enable_aux = (ENABLE_AUX_PATH != 0) ? 1'b1 : 1'b0;

endmodule : hs_arith_multi_in_uminimize_tb_wrap
