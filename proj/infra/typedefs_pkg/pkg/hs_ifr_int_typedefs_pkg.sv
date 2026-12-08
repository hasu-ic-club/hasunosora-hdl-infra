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
// FILE NAME: hs_ifr_int_typedefs_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     0.1a0
// VERSION DESCRIPTION: Initial version
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/09       Initial version
//-----------------------------------------------------------------------
// PURPOSE:
//  Package for integer type definitions
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE         DESCRIPTION            DEFAULT VALUE
//-----------------------------------------------------------------------
// N/A
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Package for integer type definitions
package hs_ifr_int_typedefs_pkg;
    // Unsigned integers
    typedef logic [7:0]  lg_uint8_t;
    typedef logic [15:0] lg_uint16_t;
    typedef logic [31:0] lg_uint32_t;
    typedef logic [63:0] lg_uint64_t;

    // Signed integers
    typedef logic signed [7:0]  lg_int8_t;
    typedef logic signed [15:0] lg_int16_t;
    typedef logic signed [31:0] lg_int32_t;
    typedef logic signed [63:0] lg_int64_t;

    // Unsigned integers (bit)
    typedef bit [7:0]  uint8_t;
    typedef bit [15:0] uint16_t;
    typedef bit [31:0] uint32_t;
    typedef bit [63:0] uint64_t;

    // Signed integers (bit)
    typedef bit signed [7:0]  int8_t;
    typedef bit signed [15:0] int16_t;
    typedef bit signed [31:0] int32_t;
    typedef bit signed [63:0] int64_t;

    // Named integers
    typedef lg_uint8_t  lg_byte_t;
    typedef lg_uint16_t lg_halfword_t;
    typedef lg_uint32_t lg_word_t;
    typedef lg_int8_t   lg_sbyte_t;
    typedef lg_int16_t  lg_shalfword_t;
    typedef lg_int32_t  lg_sword_t;
endpackage : hs_ifr_int_typedefs_pkg
