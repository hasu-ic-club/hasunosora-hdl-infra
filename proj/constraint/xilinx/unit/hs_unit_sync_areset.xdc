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
