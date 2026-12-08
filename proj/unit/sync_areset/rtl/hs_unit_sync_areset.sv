//+FHDR------------------------------------------------------------------
// Copyright 2025-2026 Hasunosora IC Design Club
// SPDX-License-Identifier: Apache-2.0 WITH SHL-2.1
//
// Licensed under the Solderpad Hardware License v 2.1 (the "License");
// you may not use this file except in compliance with the License, or,
// at your option, the Apache License version 2.0.
// You may obtain a copy of the License at
// https://solderpad.org/licenses/SHL-2.1/
//-----------------------------------------------------------------------
// FILE NAME: hs_unit_sync_areset.sv
// AUTHOR:    Onodera Tsusaki
// EMAIL:     apertureelectronic@outlook.com
//-----------------------------------------------------------------------
// RELEASE VERSION:     1.0
// VERSION DESCRIPTION: Stable Release Edition
//-----------------------------------------------------------------------
// RELEASES:
// VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
// 0.1a0      O. Tsusaki    2025/09       Initial version
// 1.0        O. Tsusaki    2026/12/07    Stable Release Edition
//                                        - Add ASYNC_REG_HINT on synchronizer DFFs
//                                        - Add Xilinx XDC/TCL constraints
//-----------------------------------------------------------------------
// PURPOSE:
//  Synchronized Asynchronous Reset (Asynchronous Reset w/ Synchronized Release)
//-----------------------------------------------------------------------
// PARAMETERS:
// PARAMETER NAME    RANGE         DESCRIPTION            DEFAULT VALUE
//-----------------------------------------------------------------------
// N/A
//-FHDR------------------------------------------------------------------

`include "hs_ifr_global.svh"

`DEFAULT_NETTYPE

// Synchronized Asynchronous Reset (Asynchronous Reset w/ Synchronized Release)
module hs_unit_sync_areset
(
    // Clock & reset
    input  logic clk,
    input  logic aresetn,

    // Reset output
    output logic synced_aresetn
);

`ASYNC_REG_HINT logic prepare_dff;
`ASYNC_REG_HINT logic output_dff;

always_ff @(posedge clk, negedge aresetn) begin : reset_gen
    if (!aresetn) begin
        prepare_dff <= '0;
        output_dff  <= '0;
    end
    else begin
        prepare_dff <= '1;
        output_dff  <= prepare_dff;
    end
end : reset_gen

assign synced_aresetn = output_dff;

endmodule : hs_unit_sync_areset
