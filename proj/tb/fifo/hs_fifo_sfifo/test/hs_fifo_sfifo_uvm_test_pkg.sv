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
// FILE NAME: hs_fifo_sfifo_uvm_test_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/16     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Package of test definition for UVM framework of hs_fifo_sfifo
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Package of test definition for UVM framework of hs_fifo_sfifo
package hs_fifo_sfifo_uvm_test_pkg;
    import uvm_pkg::*;
    import hs_ifr_misc_typedefs_pkg::*;
    import hs_fifo_sfifo_uvm_param_pkg::*;
    import hs_fifo_sfifo_uvm_seqer_pkg::*;
    import hs_fifo_sfifo_uvm_env_pkg::*;

    `include "uvm_macros.svh"

    class fifo_burst_test extends uvm_test;
        `uvm_component_utils(fifo_burst_test)
        `uvm_new_func

        fifo_verify_env env;

        // Build phase
        virtual function void build_phase(uvm_phase phase);
            int case_limit = 1000;
            if ($value$plusargs("UVM_CASELIMIT=%d", case_limit)) begin
                `uvm_info(this.get_type_name(), $sformatf("Case limit per sequence set to %0d", case_limit), UVM_LOW);
            end

            uvm_config_db #(int)::set(this, "*", "case_limit", case_limit);

            env  = new("env", this);

            super.build_phase(phase);
        endfunction : build_phase

        // Connect phase
        virtual function void connect_phase(uvm_phase phase);
            super.connect_phase(phase);
        endfunction : connect_phase

        virtual function void report_phase(uvm_phase phase);
            super.report_phase(phase);
            
            `uvm_info(this.get_type_name(), "Test done.", UVM_MEDIUM);
        endfunction : report_phase

        // Run phase
        virtual task run_phase(uvm_phase phase);
            fifo_virtual_seq vseq = new("vseq");

            vseq.starting_phase = phase;
            vseq.start(env.vsqr);
        endtask : run_phase
    endclass : fifo_burst_test
endpackage : hs_fifo_sfifo_uvm_test_pkg