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
// FILE NAME: hs_verify_functional_utils_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a1
// VERSION DESCRIPTION: Fixed Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/12     First Edition
// 0.1a1      O. Tsusaki    2026/12/7     Fix a compile error on the argument of
//                                        "outer_product_c"'s "apply" function.
//-------------------------------------------------------------------------
// PURPOSE: Functional utils for verification
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Functional utils for verification
package hs_verify_functional_utils_pkg;
    import hs_verify_lambda_pkg::*;
    
    // A class can implement the outer product
    // For each item in list A, take every item from list B in turn,
    // pair them together, and create a new object using a custom function.
    // This class will return the list of new objects
    class outer_product_c #(type DATA_TYPE_A = int,
            type DATA_TYPE_B = int,
            type DATA_TYPE_R = int
        );
        
        typedef DATA_TYPE_R rtn_type_queue[$];
        
        static function void apply(
                ref DATA_TYPE_R list_r[$],
                const ref DATA_TYPE_A list_a[$], 
                const ref DATA_TYPE_B list_b[$],
                input hs_verify_lambda_pkg::lambda_2elem_c#(        DATA_TYPE_A, DATA_TYPE_B, DATA_TYPE_R
                ) merger);

            foreach (list_a[idx_a]) begin
                foreach (list_b[idx_b]) begin
                    list_r.push_back(merger.apply(list_a[idx_a], list_b[idx_b]));
                end
            end
        endfunction : apply
    endclass : outer_product_c
endpackage : hs_verify_functional_utils_pkg