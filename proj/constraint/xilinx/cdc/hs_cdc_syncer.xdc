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
# FILE NAME: hs_cdc_syncer.xdc
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 0.2
# VERSION DESCRIPTION: Add the skip determintaion to avoid set_false_path
#                      override hs_cdc_syncer_mb and hs_cdc_syncer_gray's
#                      constraint
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 0.1a0      O. Tsusaki    2025/9/25     First Edition
# 0.2        O. Tsusaki    2026/12/7     Update to add skip determintaion to 
#                                        apply set_false_path constraint
#-------------------------------------------------------------------------
# PURPOSE: Xilinx constraint for multi-stage asynchronous synchronizer (1-bit)
#
#-FHDR--------------------------------------------------------------------

# Get synchronizer flip-flops
set sync_ffs [get_cells -quiet -hier -regexp {^.*sync_ff(_reg)?\[[0-9]+\]$}]

# Asynchronous register
set_property ASYNC_REG TRUE $sync_ffs
set_property SHREG_EXTRACT NO $sync_ffs

# Set the false path (skip instances inside hs_cdc_syncer_mb / hs_cdc_syncer_gray,
# where set_max_delay -datapath_only and set_bus_skew are applied instead;
# in Vivado, set_false_path has higher priority and would override set_max_delay)
set first_d_pin [get_pins -quiet -filter {REF_PIN_NAME == "D" && NAME !~ "*cdc_vector*"} -of [get_cells -quiet -hier -regexp {^.*sync_ff(_reg)?\[0\]$}]]
if { [llength $first_d_pin] > 0 } {
    set_false_path -to $first_d_pin
}

