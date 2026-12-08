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
# FILE NAME: hs_cdc_syncer_gray_xilinx.tcl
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
# PURPOSE: Xilinx script for Gray-encoded multi-bit synchronizer
#
#-FHDR--------------------------------------------------------------------

set xdc_file [lindex [get_files *hs_cdc_syncer_gray.xdc] 0]
if { $xdc_file ne "" } {
    set_property SCOPED_TO_REF hs_cdc_syncer_gray [get_files $xdc_file]

    # Set the processing order to LATE to ensure clocks have been created
    set_property PROCESSING_ORDER LATE [get_files $xdc_file]
}
