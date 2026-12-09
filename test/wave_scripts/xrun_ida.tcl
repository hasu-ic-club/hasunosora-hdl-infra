#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: xrun_ida.tcl
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 1.0
# VERSION DESCRIPTION: First Edition
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 1.0        O. Tsusaki    2026/12/09    First Edition
#-------------------------------------------------------------------------
# PURPOSE: Cadence Xcelium Indago (IDA) waveform database capture script
#
#-FHDR--------------------------------------------------------------------

ida_database -open -name="ida.db"
ida_probe -log -sv_flow -log_objects -sv_modules -wave -wave_probe_args "-depth all -all -memories -variables -packed 4096 -unpacked 68 -dynamic"
run
