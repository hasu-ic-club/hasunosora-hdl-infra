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
// FILE NAME: hs_ifr_misc_typedefs_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/12     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Package for misc type definitions
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Package for misc type definitions
package hs_ifr_misc_typedefs_pkg;
    // Boolean type
    typedef enum bit {
        BOOL_FALSE = 0,
        BOOL_TRUE  = 1
    } bool_e;
    
    // 4-state Boolean type
    typedef enum logic {
        LG_BOOL_FALSE   = 1'b0,
        LG_BOOL_TRUE    = 1'b1,
        LG_BOOL_Z       = 1'bz
    } lg_bool_e;

    // Edge type
    typedef enum {
        EDGE_POSEDGE = 0,
        EDGE_NEGEDGE = 1,
        EDGE_BOTH    = 2
    } edge_e;
    
    // Level type
    typedef enum {
        LEVEL_LOW  = 0,
        LEVEL_HIGH = 1,
        LEVEL_BOTH = 2
    } level_e;
    
    function automatic bit bool_to_bit(bool_e val);
        return val == BOOL_TRUE ? 1 : 0;
    endfunction : bool_to_bit
    
    function automatic bool_e bit_to_bool(bit val);
        return val == 1 ? BOOL_TRUE : BOOL_FALSE;
    endfunction : bit_to_bool
endpackage : hs_ifr_misc_typedefs_pkg
