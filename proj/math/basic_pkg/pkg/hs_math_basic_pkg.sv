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
// FILE NAME: hs_math_basic_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.2
// VERSION DESCRIPTION: Stable Release Edition, synthesis compatibility fix
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/13     First Edition
// 0.1a1      O. Tsusaki    2025/12/3     Add max/min function
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix wrong result of 'is_pow2', 'ceil_div',
//                                          'gcd', 'lcm' function on some
//                                          special input.
// 1.1        O. Tsusaki    2026/12/9     Fix some lint problems.
// 1.2        O. Tsusaki    2026/12/13    Rewrite gcd/lcm/ceil_to_nxt_pow2/hamming_dist 
//                                        as synthesizable.
//-------------------------------------------------------------------------
// PURPOSE: Basic math functions package
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Basic math functions package
package hs_math_basic_pkg;
    // ReLU
    function automatic int relu(int value);
        return (value < 0) ? 0 : value;
    endfunction : relu

    // Clamp
    function automatic int clamp(int value, int min, int max);
        if (value < min) return min;
        else if (value > max) return max;
        else return value;
    endfunction : clamp

    // Map
    function automatic int map(int value, int in_min, int in_max, int out_min, int out_max);
        automatic longint mul = (longint'(value) - longint'(in_min)) * (longint'(out_max) - longint'(out_min));
        return int'(mul / (longint'(in_max) - longint'(in_min)) + longint'(out_min));
    endfunction : map

    // Get greatest common divisor (GCD)
    function automatic int gcd(int arg_x, int arg_y);
        automatic int unsigned arg_a = (arg_x < 0) ? unsigned'(-arg_x) : unsigned'(arg_x);
        automatic int unsigned arg_b = (arg_y < 0) ? unsigned'(-arg_y) : unsigned'(arg_y);
        automatic int unsigned shift = 32'd0;

        for (int iter = 0; iter < 64; iter++) begin
            if ((arg_a != 32'd0) && (arg_b != 32'd0)) begin
                if (!arg_a[0] && !arg_b[0]) begin
                    arg_a = arg_a >> 1;
                    arg_b = arg_b >> 1;
                    shift = shift + 32'd1;
                end
                else if (!arg_a[0]) begin
                    arg_a = arg_a >> 1;
                end
                else if (!arg_b[0]) begin
                    arg_b = arg_b >> 1;
                end
                else if (arg_a >= arg_b) begin
                    arg_a = (arg_a - arg_b) >> 1;
                end
                else begin
                    arg_b = (arg_b - arg_a) >> 1;
                end
            end
        end

        return int'((arg_a | arg_b) << shift);
    endfunction : gcd

    // Get least common multiple (LCM)
    function automatic int lcm(int arg_x, int arg_y);
        automatic longint a = (arg_x < 0) ? -longint'(arg_x) : longint'(arg_x);
        automatic longint b = (arg_y < 0) ? -longint'(arg_y) : longint'(arg_y);
        automatic longint g;

        if (a == 0 || b == 0) return 0;

        g = longint'(unsigned'(gcd(arg_x, arg_y)));
        return int'((a / g) * b);
    endfunction : lcm

    // Get ceil(dividend / divisor)
    function automatic int ceil_div(int dividend, int divisor);
        automatic bit sign     = ((dividend > 0) && (divisor < 0)) || ((dividend < 0) && (divisor > 0));

        automatic int quotient = dividend / divisor;
        automatic int revised  = quotient * divisor;

        if (sign) begin
            return quotient;
        end
        else begin
            return (revised != dividend) ? quotient + 1 : quotient;
        end
    endfunction

    // Return 1 if the value is a power of 2
    function automatic bit is_pow2(int value);
        if (value <= 0) begin
            return 0;
        end

        return ((value) & (value - 1)) == 0;
    endfunction : is_pow2

    // Return the minimum power of 2 number greater than value
    function automatic int ceil_to_nxt_pow2(int value);
        automatic int unsigned val;

        if (value <= 1) return 1;

        val = unsigned'(value - 1);
        val = val | (val >> 1);
        val = val | (val >> 2);
        val = val | (val >> 4);
        val = val | (val >> 8);
        val = val | (val >> 16);
        return int'(val + 32'd1);
    endfunction : ceil_to_nxt_pow2

    // Return the maximum value of arguments
    function automatic int max(int arg_x, int arg_y);
        if (arg_x > arg_y) return arg_x;
        else               return arg_y;
    endfunction : max

    // Return the minimum value of arguments
    function automatic int min(int arg_x, int arg_y);
        if (arg_x < arg_y) return arg_x;
        else               return arg_y;
    endfunction : min

    // Return the hamming distance of 2 number (<64-bit)
    function automatic int hamming_dist(longint unsigned arg_a, longint unsigned arg_b);
        automatic longint unsigned xor_result;
        automatic int              count;

        xor_result = arg_a ^ arg_b;
        count      = 0;
        for (int i = 0; i < 64; i = i + 1) begin
            if (xor_result[i]) count = count + 1;
        end
        return count;
    endfunction : hamming_dist
endpackage : hs_math_basic_pkg
