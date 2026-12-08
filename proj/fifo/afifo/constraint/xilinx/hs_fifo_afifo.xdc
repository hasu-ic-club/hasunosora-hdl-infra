#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0 WITH SHL-2.1
#
# Licensed under the Solderpad Hardware License v 2.1 (the "License");
# you may not use this file except in compliance with the License, or,
# at your option, the Apache License version 2.0.
# You may obtain a copy of the License at
# https://solderpad.org/licenses/SHL-2.1/
#-------------------------------------------------------------------------
# FILE NAME: hs_fifo_afifo.xdc
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 1.0
# VERSION DESCRIPTION: First Edition
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 1.0        O. Tsusaki    2026/12/07    First Edition
#-------------------------------------------------------------------------
# PURPOSE: Xilinx constraint for Parameterized Asynchronous FIFO
#          (Pointer/packet-count Gray CDC paths are constrained by
#           hs_cdc_syncer_gray.xdc; this file constrains the dual-clock
#           memory read datapath when inferred as Distributed RAM or FFs)
#
#-FHDR--------------------------------------------------------------------

# Get destination (read) clock
set dst_clks [get_clocks -quiet -of [get_ports -quiet -filter {NAME =~ *dst_clk}]]

# Get Distributed RAM / register-array write-side storage cells and read-side output registers.
# Block RAM / UltraRAM primitives handle dual-clock ports natively; excluding them prevents
# relaxing synchronous BRAM/URAM read output paths.
set mem_wcells [get_cells -quiet -hier -filter {IS_SEQUENTIAL && PRIMITIVE_GROUP != "BMEM" && PRIMITIVE_GROUP != "URAM" && NAME =~ "*fifo_mem_inst/ram_reg*"}]
set mem_rcells [get_cells -quiet -hier -filter {IS_SEQUENTIAL && PRIMITIVE_GROUP != "BMEM" && PRIMITIVE_GROUP != "URAM" && NAME =~ "*fifo_mem_inst/rdata_reg*"}]

if { [llength $dst_clks] > 0 && [llength $mem_wcells] > 0 && [llength $mem_rcells] > 0 } {
    set dst_clk_period [lindex [lsort -real [get_property -quiet PERIOD $dst_clks]] 0]

    if { $dst_clk_period ne "" } {
        # Gray-pointer synchronization guarantees at least SYNC_STAGE (>= 2) dst_clk
        # cycles before a written entry is sampled by rdata_reg.
        set_max_delay -datapath_only -from ${mem_wcells} -to ${mem_rcells} ${dst_clk_period}
    }
}
