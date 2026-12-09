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
// FILE NAME: hs_arith_multi_in_uminimize.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.1
// VERSION DESCRIPTION: Stable Release Edition, lint fix
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/9      First Edition
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix data lost problem, X problem
//                                          when INPUT_NUM is not a power of 2
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
//                                        Use local signal in generate loop
//                                        instead of using global 2D-array signal.
//-------------------------------------------------------------------------
// PURPOSE: Get the value and index of minimum (unsigned)
//          item from multiple inputs.
//          Note: If multiple elements share the minimum value, the core
//                arbitrarily selects the index of one of them.
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Get the value and index of minimum (unsigned) item from multiple inputs
module hs_arith_multi_in_uminimize
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter  int    DATA_WIDTH      = 32,
    parameter  int    INPUT_NUM       = 4,
    parameter  bool_e ENABLE_AUX_PATH = BOOL_TRUE,
    parameter  type   AUX_DATA_TYPE   = logic,

    `LP_MODULE int    INDEX_WIDTH     = $clog2(INPUT_NUM)
)
(
    input  logic         [DATA_WIDTH - 1:0]  din              [INPUT_NUM],
    input  AUX_DATA_TYPE                     aux_din          [INPUT_NUM],
    input  logic                             valid            [INPUT_NUM],

    output logic         [DATA_WIDTH - 1:0]  minimal_value,
    output AUX_DATA_TYPE                     minimal_aux_data,
    output logic         [INDEX_WIDTH - 1:0] minimal_index,
    output logic                             minimal_valid
);


genvar               lvl, index;

typedef struct packed
{
    AUX_DATA_TYPE             aux_data;
    logic [INDEX_WIDTH - 1:0] idx;
} min_aux_bundle_s;

typedef logic [DATA_WIDTH - 1:0] data_t;

localparam       int MIN2_LEVEL       = $clog2(INPUT_NUM);
localparam       int INPUT_NUM_UPCEIL = 2 ** MIN2_LEVEL;

`GENERATE_START
for (lvl = 0; lvl <= MIN2_LEVEL; lvl++) begin : g_min_levels
    localparam int STAGE_WIDTH = INPUT_NUM_UPCEIL >> lvl;

    data_t           stage_val [STAGE_WIDTH];
    min_aux_bundle_s stage_aux [STAGE_WIDTH];
    logic            stage_valid [STAGE_WIDTH];

    if (lvl == 0) begin : g_stage_in
        for (index = 0; index < INPUT_NUM_UPCEIL; index++) begin : g_min_inputs
            if (index < INPUT_NUM) begin : g_min_input_in_range
                assign stage_val[index]          = din[index];
                assign stage_aux[index].idx      = INDEX_WIDTH'(index);
                assign stage_aux[index].aux_data = aux_din[index];
                assign stage_valid[index]        = valid[index];
            end : g_min_input_in_range
            else begin : g_min_input_padding
                assign stage_val[index]          = '0;
                assign stage_aux[index].idx      = INDEX_WIDTH'(index);
                assign stage_aux[index].aux_data = '0;
                assign stage_valid[index]        = '0;
            end : g_min_input_padding
        end : g_min_inputs
    end : g_stage_in
    else begin : g_stage_min
        for (index = 0; index < STAGE_WIDTH; index++) begin : g_min_level
            hs_arith_dual_in_uminimize #(
                .DATA_WIDTH     (DATA_WIDTH      ),
                .ENABLE_AUX_PATH(BOOL_TRUE       ),
                .AUX_DATA_TYPE  (min_aux_bundle_s)
            )
            d_in_min_inst
            (
                .din0            (g_min_levels[lvl - 1].stage_val[index]                ),
                .din1            (g_min_levels[lvl - 1].stage_val[index + STAGE_WIDTH]  ),
                .din0_valid      (g_min_levels[lvl - 1].stage_valid[index]              ),
                .din1_valid      (g_min_levels[lvl - 1].stage_valid[index + STAGE_WIDTH]),
                .aux_din0        (g_min_levels[lvl - 1].stage_aux[index]                ),
                .aux_din1        (g_min_levels[lvl - 1].stage_aux[index + STAGE_WIDTH]  ),
                .minimal_value   (stage_val[index]                                      ),
                .minimal_aux_data(stage_aux[index]                                      ),
                .minimal_index   (                                                      ),
                .minimal_valid   (stage_valid[index]                                    )
            );
        end : g_min_level
    end : g_stage_min
end : g_min_levels
`GENERATE_END

assign minimal_index = g_min_levels[MIN2_LEVEL].stage_aux[0].idx;
assign minimal_value = g_min_levels[MIN2_LEVEL].stage_val[0];
assign minimal_valid = g_min_levels[MIN2_LEVEL].stage_valid[0];

`GENERATE_START
if (ENABLE_AUX_PATH == BOOL_TRUE) begin : g_enable_aux_path
    assign minimal_aux_data = g_min_levels[MIN2_LEVEL].stage_aux[0].aux_data;
end : g_enable_aux_path
else begin : g_disable_aux_path
    assign minimal_aux_data = '0;
end : g_disable_aux_path
`GENERATE_END

endmodule : hs_arith_multi_in_uminimize
