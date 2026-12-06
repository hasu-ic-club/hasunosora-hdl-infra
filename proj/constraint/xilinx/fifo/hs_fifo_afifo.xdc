#+FHDR--------------------------------------------------------------------
# Copyright (C) 2025 Hasunosora IC Design Club
# MIT License
# Permission is hereby granted, free of charge, to any person obtaining a
# copy of this design and associated documentation files (the “Design”),
# to deal in the Design without restriction, including without limitation
# the rights to use, copy, modify, merge, publish, distribute, sublicense,
# and/or sell copies of the Design, and to permit persons to whom the
# Design is furnished to do so, subject to the following conditions:
# The above copyright notice and this permission notice shall be included
# in all copies or substantial portions of the Design.
#
# THE DESIGN IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND,
# EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
# MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
# IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
# DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
# TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
# DESIGN OR THE USE OR OTHER DEALINGS IN THE DESIGN.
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
