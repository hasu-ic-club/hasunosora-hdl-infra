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
// FILE NAME: hs_arith_dual_in_uminimize_tb_wrap.sv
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
//  Simulation wrapper for hs_arith_dual_in_uminimize mapping integer
//  ENABLE_AUX_PATH and AUX_WIDTH vlogparams into bool_e and AUX_DATA_TYPE.
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE       DESCRIPTION                   DEFAULT VALUE
// DATA_WIDTH        >= 1        Data bit width                32
// ENABLE_AUX_PATH   0, 1        0: disabled, 1: enabled       1
// AUX_WIDTH         >= 1        Auxiliary data bit width      16
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Simulation wrapper for hs_arith_dual_in_uminimize
module hs_arith_dual_in_uminimize_tb_wrap
import hs_ifr_misc_typedefs_pkg::*;
#(
    parameter int DATA_WIDTH      = 32,
    parameter int ENABLE_AUX_PATH = 1,
    parameter int AUX_WIDTH       = 16
)
(
    input  logic [DATA_WIDTH - 1:0] din0,
    input  logic [DATA_WIDTH - 1:0] din1,
    input  logic                    din0_valid,
    input  logic                    din1_valid,

    input  logic [AUX_WIDTH - 1:0]  aux_din0,
    input  logic [AUX_WIDTH - 1:0]  aux_din1,

    output logic [DATA_WIDTH - 1:0] minimal_value,
    output logic [AUX_WIDTH - 1:0]  minimal_aux_data,
    output logic                    minimal_index,
    output logic                    minimal_valid,

    // Export configuration flag as a port for uniform VPI access
    output logic                    tb_enable_aux
);

localparam bool_e AUX_EN_CAST = (ENABLE_AUX_PATH != 0) ? BOOL_TRUE : BOOL_FALSE;

// DUV
hs_arith_dual_in_uminimize #(
    .DATA_WIDTH     (DATA_WIDTH             ),
    .ENABLE_AUX_PATH(AUX_EN_CAST            ),
    .AUX_DATA_TYPE  (logic [AUX_WIDTH - 1:0])
)
DUV (
    .din0            (din0            ),
    .din1            (din1            ),
    .din0_valid      (din0_valid      ),
    .din1_valid      (din1_valid      ),
    .aux_din0        (aux_din0        ),
    .aux_din1        (aux_din1        ),
    .minimal_value   (minimal_value   ),
    .minimal_aux_data(minimal_aux_data),
    .minimal_index   (minimal_index   ),
    .minimal_valid   (minimal_valid   )
);

assign tb_enable_aux = (ENABLE_AUX_PATH != 0) ? 1'b1 : 1'b0;

endmodule : hs_arith_dual_in_uminimize_tb_wrap
