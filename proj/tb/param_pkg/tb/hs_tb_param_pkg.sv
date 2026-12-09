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
// FILE NAME: hs_tb_param_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: First Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 1.0        O. Tsusaki    2026/12/08    First Edition
//-----------------------------------------------------------------------
// PURPOSE:
//  Simulation-only parameter conversion utilities for testbench wrappers.
//  Parses packed ASCII hex strings with a mandatory leading "h"/"H" prefix
//  (e.g. "h0", "hA5A5_5A5A", up to TB_HEX_MAX_CHARS chars / TB_HEX_MAX_BITS
//  bits). The leading "h" ensures Xcelium -f never misparses numeric tokens
//  such as "0" or "0xA5A5" as binary integers.
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Shared testbench parameter helper package
package hs_tb_param_pkg;

localparam int TB_HEX_MAX_CHARS   = 64;
localparam int TB_HEX_MAX_BITS    = TB_HEX_MAX_CHARS * 4;
localparam int TB_HEX_FIELD_WIDTH = TB_HEX_MAX_CHARS * 8;

// Return 1 iff hex_str starts with "h"/"H" followed by at least one hex digit
// (0-9, a-f, A-F) with optional "_" separators.
function automatic bit tb_is_valid_hex(
    input logic [TB_HEX_FIELD_WIDTH - 1:0] hex_str
);
    logic [7:0] ch;
    bit         saw_prefix;
    bit         saw_digit;

    saw_prefix = 1'b0;
    saw_digit  = 1'b0;

    for (int i = TB_HEX_MAX_CHARS - 1; i >= 0; i--) begin
        ch = hex_str[i * 8 +: 8];
        if (!saw_prefix) begin
            if (ch == 8'h00) begin
                continue;
            end
            if (ch == "h" || ch == "H") begin
                saw_prefix = 1'b1;
                continue;
            end
            return 1'b0;
        end

        if (ch == "_") begin
            continue;
        end else if ((ch >= "0" && ch <= "9") || (ch >= "a" && ch <= "f") || (ch >= "A" && ch <= "F")) begin
            saw_digit = 1'b1;
        end else begin
            return 1'b0;
        end
    end
    return saw_prefix && saw_digit;
endfunction : tb_is_valid_hex

// Parse a packed ASCII hex string ("h<hex_digits>") into a wide bit vector.
// Operates on a fixed-width packed byte vector rather than SV string methods so
// constant-function evaluation works uniformly in both Verilator and Xcelium.
function automatic logic [TB_HEX_MAX_BITS - 1:0] tb_parse_hex(
    input logic [TB_HEX_FIELD_WIDTH - 1:0] hex_str
);
    logic [TB_HEX_MAX_BITS - 1:0] result;
    logic [7:0]                   ch;

    result = '0;
    for (int i = TB_HEX_MAX_CHARS - 1; i >= 0; i--) begin
        ch = hex_str[i * 8 +: 8];
        if (ch == 8'h00 || ch == "_" || ch == "h" || ch == "H") begin
            continue;
        end else if (ch >= "0" && ch <= "9") begin
            result = (result << 4) | TB_HEX_MAX_BITS'(8'(ch - "0"));
        end else if (ch >= "a" && ch <= "f") begin
            result = (result << 4) | TB_HEX_MAX_BITS'(8'(ch - "a") + 8'd10);
        end else if (ch >= "A" && ch <= "F") begin
            result = (result << 4) | TB_HEX_MAX_BITS'(8'(ch - "A") + 8'd10);
        end
    end
    return result;
endfunction : tb_parse_hex

endpackage : hs_tb_param_pkg
