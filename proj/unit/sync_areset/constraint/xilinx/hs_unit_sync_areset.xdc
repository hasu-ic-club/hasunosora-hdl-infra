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
# FILE NAME: hs_unit_sync_areset.xdc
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
# PURPOSE: Xilinx constraint for synchronized asynchronous reset bridge
#
#-FHDR--------------------------------------------------------------------

# Get reset synchronizer flip-flops
set rst_ffs [get_cells -quiet -hier -filter {IS_SEQUENTIAL} -regexp {^.*(prepare_dff|output_dff)(_reg)?$}]

if { [llength $rst_ffs] > 0 } {
    # Prevent replication and keep stages tightly placed for metastability MTBF
    set_property ASYNC_REG TRUE $rst_ffs
    set_property SHREG_EXTRACT NO $rst_ffs

    # False path on asynchronous reset pins (CLR/PRE)
    set rst_pins [get_pins -quiet -filter {REF_PIN_NAME == "CLR" || REF_PIN_NAME == "PRE"} -of $rst_ffs]
    if { [llength $rst_pins] > 0 } {
        set_false_path -to $rst_pins
    }
}
