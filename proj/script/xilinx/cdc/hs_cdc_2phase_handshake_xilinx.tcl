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
# FILE NAME: hs_cdc_2phase_handshake_xilinx.tcl
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 0.1a1
# VERSION DESCRIPTION: First Edition
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 0.1a0      O. Tsusaki    2025/9/26     First Edition
# 0.1a1      O. Tsusaki    2025/10/22    Add processing order setting to 
#                                        solve clock creation issue
#-------------------------------------------------------------------------
# PURPOSE: Xilinx script for 2-phase clock domain cross for multi-bit 
#          data with handshake control
#
#-FHDR--------------------------------------------------------------------

set xdc_file [lindex [get_files *hs_cdc_2phase_handshake.xdc] 0]
if { $xdc_file ne "" } {
    set_property SCOPED_TO_REF hs_cdc_2phase_handshake [get_files $xdc_file]

    # Set the processing order to LATE to ensure the clock has been created
    set_property PROCESSING_ORDER LATE [get_files $xdc_file]
}
