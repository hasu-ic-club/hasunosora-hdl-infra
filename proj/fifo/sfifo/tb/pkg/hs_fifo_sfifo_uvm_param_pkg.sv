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
// FILE NAME: hs_fifo_sfifo_uvm_param_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/18     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Package of parameter definitions for UVM framework of hs_fifo_sfifo
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Package of parameter definitions for UVM framework of hs_fifo_sfifo
package hs_fifo_sfifo_uvm_param_pkg;
    import hs_ifr_misc_typedefs_pkg::*;

    // Default parameters
    `ifndef UVM_PARAM_DATA_WIDTH
    `define UVM_PARAM_DATA_WIDTH       16
    `endif

    `ifndef UVM_PARAM_FIFO_DEPTH
    `define UVM_PARAM_FIFO_DEPTH       32
    `endif

    `ifndef UVM_PARAM_ALMOST_FULL_LVL
    `define UVM_PARAM_ALMOST_FULL_LVL  `UVM_PARAM_FIFO_DEPTH
    `endif

    `ifndef UVM_PARAM_ALMOST_EMPTY_LVL
    `define UVM_PARAM_ALMOST_EMPTY_LVL 0
    `endif

    `ifndef UVM_PARAM_EN_LAST_SIGNAL
    `define UVM_PARAM_EN_LAST_SIGNAL   0
    `endif

    `ifndef UVM_PARAM_EN_PACKET_MODE
    `define UVM_PARAM_EN_PACKET_MODE   0
    `endif

    `ifndef UVM_PARAM_EN_DROP_PACKET
    `define UVM_PARAM_EN_DROP_PACKET   0
    `endif

    `ifndef UVM_PARAM_EN_PEEK_MODE
    `define UVM_PARAM_EN_PEEK_MODE     0
    `endif

    `ifndef UVM_PARAM_EN_OUTPUT_REG
    `define UVM_PARAM_EN_OUTPUT_REG    0
    `endif

    localparam type   DATA_TYPE        = logic[`UVM_PARAM_DATA_WIDTH - 1:0];
    localparam int    FIFO_DEPTH       = `UVM_PARAM_FIFO_DEPTH;
    localparam int    ALMOST_FULL_LVL  = `UVM_PARAM_ALMOST_FULL_LVL;
    localparam int    ALMOST_EMPTY_LVL = `UVM_PARAM_ALMOST_EMPTY_LVL;
    localparam bool_e EN_LAST_SIGNAL   = bit_to_bool(`UVM_PARAM_EN_LAST_SIGNAL);
    localparam bool_e EN_PACKET_MODE   = bit_to_bool(`UVM_PARAM_EN_PACKET_MODE);
    localparam bool_e EN_DROP_PACKET   = bit_to_bool(`UVM_PARAM_EN_DROP_PACKET);
    localparam bool_e EN_PEEK_MODE     = bit_to_bool(`UVM_PARAM_EN_PEEK_MODE  );
    localparam bool_e EN_OUTPUT_REG    = bit_to_bool(`UVM_PARAM_EN_OUTPUT_REG );
endpackage : hs_fifo_sfifo_uvm_param_pkg
