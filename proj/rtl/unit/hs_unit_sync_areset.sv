//+FHDR------------------------------------------------------------------
// Copyright (C) 2025 Hasunosora IC Design Club
// MIT License
// Permission is hereby granted, free of charge, to any person obtaining a 
// copy of this design and associated documentation files (the “Design”), 
// to deal in the Design without restriction, including without limitation 
// the rights to use, copy, modify, merge, publish, distribute, sublicense, 
// and/or sell copies of the Design, and to permit persons to whom the 
// Design is furnished to do so, subject to the following conditions:
// The above copyright notice and this permission notice shall be included 
// in all copies or substantial portions of the Design.
//
// THE DESIGN IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, 
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF 
// MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. 
// IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, 
// DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, 
// TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE 
// DESIGN OR THE USE OR OTHER DEALINGS IN THE DESIGN.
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
