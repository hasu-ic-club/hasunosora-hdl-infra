# Components

This document lists all available components in `hasunosora-hdl-infra`.

- **Core Name**: FuseSoC VLNV identifier (`hasunosora:<category>:<component_name>`) without version.
- **RTL**: `O` if synthesizable RTL module(s) are included, `-` otherwise (e.g., headers, packages, or interface-only definitions).
- **Testbench**: `UVM`, `Cocotb`, or `-` if no testbench is currently provided.
- **Doc**: Documentation links.

## Arithmetic

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_arith_binary_gray_cvt` | `hasunosora:arith:binary_gray_cvt` | `1.1` | Combinational binary-Gray converter (forward/reverse) | O | Cocotb | - |
| `hs_arith_dual_in_uminimize` | `hasunosora:arith:dual_in_uminimize` | `1.1` | Get the value and index of the minimum (unsigned) item from 2 inputs | O | Cocotb | - |
| `hs_arith_multi_in_uadder` | `hasunosora:arith:multi_in_uadder` | `1.1` | Multiple-input unsigned adder | O | Cocotb | - |
| `hs_arith_multi_in_uadder_pipe` | `hasunosora:arith:multi_in_uadder_pipe` | `1.1` | Pipelined multiple-input unsigned adder | O | Cocotb | - |
| `hs_arith_multi_in_uminimize` | `hasunosora:arith:multi_in_uminimize` | `1.1` | Get the value and index of the minimum (unsigned) item from multiple inputs | O | Cocotb | - |

## CDC

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_cdc_2phase` | `hasunosora:cdc:2phase` | `1.0` | 2-phase clock domain crossing for multi-bit data | O | - | - |
| `hs_cdc_2phase_handshake` | `hasunosora:cdc:2phase_handshake` | `1.0` | 2-phase clock domain crossing for multi-bit data with handshake control | O | - | - |
| `hs_cdc_pulse_syncer` | `hasunosora:cdc:pulse_syncer` | `1.0` | Robust clock domain crossing synchronizer for pulse signals | O | - | - |
| `hs_cdc_syncer` | `hasunosora:cdc:syncer` | `0.1a0` | Multi-stage asynchronous synchronizer (1-bit) | O | - | - |
| `hs_cdc_syncer_gray` | `hasunosora:cdc:syncer_gray` | `1.0` | Gray-encoded multi-bit synchronizer | O | - | - |
| `hs_cdc_syncer_mb` | `hasunosora:cdc:syncer_mb` | `0.1a0` | Multi-bit multi-stage asynchronous synchronizer | O | - | - |

## Datapath

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_dpath_ce_chain` | `hasunosora:dpath:ce_chain` | `1.0` | Parameterized shift register (SFR) for clock-enable chain | O | - | - |
| `hs_dpath_sfr` | `hasunosora:dpath:sfr` | `0.1a0` | Parameterized shift register (SFR) | O | - | - |
| `hs_dpath_sfr_ce` | `hasunosora:dpath:sfr_ce` | `0.1a0` | Parameterized shift register (SFR) with clock enable | O | - | - |
| `hs_dpath_sfr_ce_chain` | `hasunosora:dpath:sfr_ce_chain` | `1.0` | Parameterized shift register (SFR) with clock-enable chain | O | - | - |
| `hs_dpath_sfr_ce_sclr` | `hasunosora:dpath:sfr_ce_sclr` | `0.1a0` | Parameterized shift register (SFR) with clock enable and synchronous clear | O | - | - |
| `hs_dpath_sfr_ce_tap` | `hasunosora:dpath:sfr_ce_tap` | `0.1a0` | Parameterized shift register (SFR) with tapped clock enable and tapped outputs | O | - | - |
| `hs_dpath_skid_buffer` | `hasunosora:dpath:skid_buffer` | `1.0` | Handshake pipeline (skid buffer) | O | - | - |

## FIFO

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_fifo_afifo` | `hasunosora:fifo:afifo` | `1.0` | Parameterized Asynchronous FIFO | O | UVM | - |
| `hs_fifo_sfifo` | `hasunosora:fifo:sfifo` | `1.0` | Parameterized Synchronous FIFO | O | UVM | - |

## Interface

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_bus_amba_pkg` | `hasunosora:bus:amba_pkg` | `1.0` | Standard ARM AMBA type definition package | - | - | - |
| `hs_bus_amba_axi` | `hasunosora:bus:amba_axi` | `1.0` | Standard ARM AMBA AXI5-Full interface | - | - | - |
| `hs_bus_amba_axilite` | `hasunosora:bus:amba_axilite` | `1.0` | Standard ARM AMBA AXI5-Lite interface and wire/interface converters (`w2mif`/`w2sif`) | O | - | - |
| `hs_bus_amba_axis` | `hasunosora:bus:amba_axis` | `1.0` | Standard ARM AMBA AXI4-Stream interface and wire/interface converters (`w2mif`/`w2sif`) | O | - | - |

## Math

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_math_basic_pkg` | `hasunosora:math:basic_pkg` | `1.1` | Basic math functions package | - | - | - |

## Memory

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_mem_dpram_asyncrd` | `hasunosora:mem:dpram_asyncrd` | `1.0` | Dual-port RAM (1W/2R) with latency = 0 (asynchronous read) | O | - | - |
| `hs_mem_sdpram` | `hasunosora:mem:sdpram` | `1.0` | Simple dual-port RAM (1W/1R) with latency = 1 | O | - | - |
| `hs_mem_sdpram_2clk` | `hasunosora:mem:sdpram_2clk` | `1.0` | Dual-clock simple dual-port RAM (1W/1R) with latency = 1 | O | - | - |
| `hs_mem_spram` | `hasunosora:mem:spram` | `1.0` | Single-port RAM (1WR) with latency = 1 | O | - | - |
| `hs_mem_spram_asyncrd` | `hasunosora:mem:spram_asyncrd` | `1.0` | Single-port RAM (1WR) with latency = 0 (asynchronous read) | O | - | - |
| `hs_mem_tdpram` | `hasunosora:mem:tdpram` | `1.0` | True dual-port RAM (2WR) with latency = 1 or 2 | O | - | - |

## Unit

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_unit_dff` | `hasunosora:unit:dff` | `0.1a0` | Parameterized D flip-flop (DFF) | O | Cocotb | - |
| `hs_unit_dff_ce` | `hasunosora:unit:dff_ce` | `0.1a0` | Parameterized D flip-flop (DFF) with clock enable | O | Cocotb | - |
| `hs_unit_dff_ce_sclr` | `hasunosora:unit:dff_ce_sclr` | `0.1a0` | Parameterized D flip-flop (DFF) with clock enable and synchronous clear | O | Cocotb | - |
| `hs_unit_dff_noreset` | `hasunosora:unit:dff_noreset` | `0.1a0` | Parameterized D flip-flop (DFF) without reset | O | Cocotb | - |
| `hs_unit_dff_noreset_ce` | `hasunosora:unit:dff_noreset_ce` | `0.1a0` | Parameterized D flip-flop (DFF) without reset, with clock enable | O | Cocotb | - |
| `hs_unit_sedge_det` | `hasunosora:unit:sedge_det` | `1.1` | Synchronized edge detector | O | Cocotb | - |
| `hs_unit_sync_areset` | `hasunosora:unit:sync_areset` | `1.0` | Synchronized asynchronous reset (asynchronous assert, synchronous release) | O | Cocotb | - |

## Infrastructure

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_ifr_include` | `hasunosora:infra:include` | `0.1a0` | Global header macros (`hs_ifr_global.svh`) | - | - | - |
| `hs_ifr_typedefs_pkg` | `hasunosora:infra:typedefs_pkg` | `0.1a0` | Common integer and miscellaneous typedef packages | - | - | - |

## Verification

| Component | Core Name | Latest Version | Description | RTL | Testbench | Doc |
| --- | --- | --- | --- | :---: | :---: | :---: |
| `hs_verify_functional_utils_pkg` | `hasunosora:verify:functional_utils_pkg` | `0.1a1` | Functional utilities package for verification | - | - | - |
| `hs_verify_lambda_pkg` | `hasunosora:verify:lambda_pkg` | `0.1a0` | Lambda function classes package for verification | - | - | - |
