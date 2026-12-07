//+FHDR--------------------------------------------------------------------
// Copyright (C) 2025 Hasunosora IC Design Club
// MIT License
// Permission is hereby granted, free of charge, to any person obtaining a 
// copy of this design and associated documentation files (the “Design”), 
// to deal in the Design without restriction, including without limitation 
// the rights to use, copy, modify, merge, publish, distribute, sublicense, 
// and/or sell copies of the Design, and to permit persons to whom the 
// Design is furnished to do so, subject to the following conditions:
// The above copyright notice and this permission notice shall be included 
// in all copies or substantial portions of the Design.
//
// THE DESIGN IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, 
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF 
// MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. 
// IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, 
// DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, 
// TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE 
// DESIGN OR THE USE OR OTHER DEALINGS IN THE DESIGN.
//-------------------------------------------------------------------------
// FILE NAME: hs_math_basic_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 1.0
// VERSION DESCRIPTION: Stable Release Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/13     First Edition
// 0.1a1      O. Tsusaki    2025/12/3     Add max/min function
// 1.0        O. Tsusaki    2026/12/7     Stable Release Edition
//                                        - Fix wrong result of 'is_pow2', 'ceil_div',
//                                          'gcd', 'lcm' function on some
//                                          special input.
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
        automatic int a = (arg_x < 0) ? -arg_x : arg_x;
        automatic int b = (arg_y < 0) ? -arg_y : arg_y;
        if (b == 0) return a;
        else        return gcd(b, a % b);
    endfunction : gcd

    // Get least common multiple (LCM)
    function automatic int lcm(int arg_x, int arg_y);
        automatic longint a = (arg_x < 0) ? -longint'(arg_x) : longint'(arg_x);
        automatic longint b = (arg_y < 0) ? -longint'(arg_y) : longint'(arg_y);
        if (a == 0 || b == 0) return 0;
        return int'((a / gcd(arg_x, arg_y)) * b);
    endfunction : lcm

    // Get ceil(dividend / divisor)
    function automatic int ceil_div(int dividend, int divisor);
        automatic int sign = ((dividend > 0) && (divisor < 0)) || ((dividend < 0) && (divisor > 0));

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
        automatic int bits = $clog2(value); 

        if (value <= 1) return 1;
        if (is_pow2(value)) return value;
        
        return 2 ** bits;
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
        longint xor_result = arg_a ^ arg_b;
        return $countones(xor_result);
    endfunction : hamming_dist
endpackage : hs_math_basic_pkg