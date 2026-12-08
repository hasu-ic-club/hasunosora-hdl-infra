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
# FILE NAME: hs_cdc_syncer_gray.xdc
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
# PURPOSE: Xilinx constraint for Gray-encoded multi-bit synchronizer
#
#-FHDR--------------------------------------------------------------------

# Get source and destination clocks
set src_clks [get_clocks -quiet -of [get_ports -quiet -filter {NAME =~ *src_clk}]]
set dst_clks [get_clocks -quiet -of [get_ports -quiet -filter {NAME =~ *dst_clk}]]

# Get source Gray-code registers and first-stage destination synchronizer registers
set src_dffs [get_cells -quiet -hier -filter {IS_SEQUENTIAL} -regexp {^.*src_gray_dff_inst/dff(_reg)?(\[[0-9]+\])?$}]
set dst_first_dffs [get_cells -quiet -hier -filter {IS_SEQUENTIAL} -regexp {^.*cdc_syncer_inst/.*sync_ff(_reg)?\[0\]$}]

if { [llength $src_clks] > 0 && [llength $dst_clks] > 0 && [llength $src_dffs] > 0 && [llength $dst_first_dffs] > 0 } {
    # Get minimum period across all clocks on src_clk and dst_clk
    set src_clk_period [lindex [lsort -real [get_property -quiet PERIOD $src_clks]] 0]
    set dst_clk_period [lindex [lsort -real [get_property -quiet PERIOD $dst_clks]] 0]

    if { $src_clk_period ne "" && $dst_clk_period ne "" } {
        set min_clk_period [expr {min(${src_clk_period}, ${dst_clk_period})}]

        # Constrain datapath delay and bus skew across Gray-coded bits
        set_max_delay -datapath_only -from ${src_dffs} -to ${dst_first_dffs} ${min_clk_period}
        set_bus_skew -from ${src_dffs} -to ${dst_first_dffs} ${min_clk_period}
    }
}
