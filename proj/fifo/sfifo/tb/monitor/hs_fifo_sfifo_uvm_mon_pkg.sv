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
// FILE NAME: hs_fifo_sfifo_uvm_mon_pkg.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-------------------------------------------------------------------------
// RELEASE VERSION: 0.1a0
// VERSION DESCRIPTION: First Edition
//-------------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/9/15     First Edition
//-------------------------------------------------------------------------
// PURPOSE: Package of monitor definition for UVM framework of hs_fifo_sfifo
//
//-------------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME      RANGE       DESCRIPTION                 DEFAULT VALUE
// N/A
//-FHDR--------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Package of monitor definition for UVM framework of hs_fifo_sfifo
package hs_fifo_sfifo_uvm_mon_pkg;
    import uvm_pkg::*;
    import hs_ifr_misc_typedefs_pkg::*;
    import hs_fifo_sfifo_uvm_param_pkg::*;
    import hs_fifo_sfifo_uvm_seqitem_pkg::*;

    `include "uvm_macros.svh"

    class pending_tr#(parameter type TR_TYPE = logic);
        TR_TYPE tr;
        bit     pend;
    endclass

    class fifo_write_mon extends uvm_monitor;
        virtual hs_fifo_sfifo_duv_if.wr      vif;

        uvm_analysis_port#(fifo_write_mon_tr) ap;

        `uvm_component_utils(fifo_write_mon)
        `uvm_new_func

        // Build phase
        function void build_phase(uvm_phase phase);
            super.build_phase(phase);

            if (!uvm_config_db#(virtual hs_fifo_sfifo_duv_if.wr)::get(this, "", "vif", vif)) begin
                `uvm_fatal(get_type_name(), "Virtual interface has not configured");
            end

            ap         = new("ap", this);
        endfunction : build_phase

        // Run phase
        task run_phase(uvm_phase phase);
            @(posedge vif.aresetn); // Wait for reset released

            forever begin
                @(vif.cb_wr);
  
                if (vif.cb_wr_mon.wvalid_i && vif.cb_wr_mon.wready) begin
                    fifo_write_mon_tr tr      = fifo_write_mon_tr::type_id::create("wr_mon");

                    tr.data                   = vif.cb_wr_mon.wdata_i;
                    tr.last                   = vif.cb_wr_mon.wlast_i;
                    tr.drop                   = vif.cb_wr_mon.wdrop_i;
                    tr.level                  = int'(vif.cb_wr_mon.level);
                    tr.almost_full            = vif.cb_wr_mon.walmost_full;

                    ap.write(tr);
                end
            end
        endtask : run_phase
    endclass : fifo_write_mon

    class fifo_read_mon extends uvm_monitor;
        virtual hs_fifo_sfifo_duv_if.rd     vif;

        uvm_analysis_port#(fifo_read_mon_tr) ap;

        `uvm_component_utils(fifo_read_mon)
        `uvm_new_func

        // Build phase
        function void build_phase(uvm_phase phase);
            super.build_phase(phase);

            if (!uvm_config_db#(virtual hs_fifo_sfifo_duv_if.rd)::get(this, "", "vif", vif)) begin
                `uvm_fatal(get_type_name(), "Virtual interface has not configured");
            end

            ap = new("ap", this);
        endfunction : build_phase

        // Run phase
        task run_phase(uvm_phase phase);
            @(posedge vif.aresetn); // Wait for reset released

            forever begin
                @(vif.cb_rd);

                if (vif.cb_rd_mon.rvalid && vif.cb_rd_mon.rready_i) begin
                    fifo_read_mon_tr tr        = fifo_read_mon_tr::type_id::create("rd_mon");

                    tr.data                    = vif.cb_rd_mon.rdata;
                    tr.last                    = vif.cb_rd_mon.rlast;
                    tr.peek                    = vif.cb_rd_mon.rpeek_i;
                    tr.level                   = int'(vif.cb_rd_mon.level);
                    tr.almost_empty            = vif.cb_rd_mon.ralmost_empty;

                    ap.write(tr);
                end
            end
        endtask : run_phase
    endclass : fifo_read_mon
endpackage : hs_fifo_sfifo_uvm_mon_pkg