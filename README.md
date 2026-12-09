<div align="center">

# `Hasunosora HDL Infra`

**A modular, type-generic SystemVerilog RTL infrastructure library for FPGA & ASIC design.**

[![License: SHL-2.1](https://img.shields.io/badge/License-SHL--2.1-blue.svg)](LICENSE.SHL-2.1)
[![Language: SystemVerilog](https://img.shields.io/badge/Language-SystemVerilog-informational.svg)](proj)
[![Package Manager: FuseSoC](https://img.shields.io/badge/Package%20Manager-FuseSoC-success.svg)](https://github.com/olofk/fusesoc)
[![CI Lint & Sim](https://github.com/hasu-ic-club/hasunosora-hdl-infra/actions/workflows/ci-lint-sim-verilator.yml/badge.svg)](https://github.com/hasu-ic-club/hasunosora-hdl-infra/actions/workflows/ci-lint-sim-verilator.yml)

[Components](COMPONENTS.md) · [Quick Start](#quick-start) · [Verification & Testing](#verification--testing) · [Architecture & Macros](#tool-compatibility--macros) · [FPGA Constraints](#fpga-timing-constraints) · [Contributing](#contributing)

</div>

---

## Overview

`hasunosora-hdl-infra` is an open-source collection of reusable SystemVerilog RTL building blocks, bus interfaces, packages, and FPGA timing constraints developed and maintained by the **Hasunosora IC Design Club**.

Whether you are **learning digital design**, **prototyping on an FPGA**, or **building an ASIC/SoC subsystem**, this library aims to save you from re-writing error-prone primitives (FIFOs, CDC synchronizers, skid buffers, RAM wrappers, AMBA interfaces, arithmetic trees) while keeping every module readable, clean, and easy to integrate.

### Key Highlights

- **Type-Generic SystemVerilog**: Datapath, FIFO, memory, and CDC blocks accept arbitrary `parameter type DATA_TYPE` (including packed `struct`s), eliminating boilerplate bit-slicing and packing logic.
- **Pick Only What You Need (FuseSoC)**: Every component ships with its own FuseSoC (CAPI2) `.core` descriptor so you can pull in a single DFF, skid buffer, or async FIFO with automatic dependency resolution.
- **Bundled Xilinx/Vivado CDC Constraints**: Clock-domain crossing primitives, the asynchronous FIFO, and the reset synchronizer ship with scoped XDC/Tcl constraints (`SCOPED_TO_REF`, `ASYNC_REG`, `set_max_delay -datapath_only`, `set_bus_skew`) that attach automatically in Vivado flows.
- **Feature-Rich Core Blocks**:
  - Synchronous & asynchronous FIFOs with optional packet mode, packet drop, peek mode (SFIFO), output register, and almost-full/empty flags.
  - Multi-mode handshake pipeline (`hs_dpath_skid_buffer`) trading off throughput vs. area/timing.
  - AMBA AXI5-Full, AXI5-Lite, and AXI4-Stream SystemVerilog interfaces with built-in SVA protocol assertions and wire-to-interface adapters.
- **Cross-Tool Portability**: Compile-time compatibility macros in `hs_ifr_global.svh` enforce strict linting (`default_nettype none`) while remaining easy to adapt to older simulators and synthesis tools.
- **Permissive Hardware License (SHL-2.1)**: Licensed under the Solderpad Hardware License v2.1 (Apache-2.0 wraparound) — free for academic, personal, and commercial use.

---

## Component Catalog

The library currently provides **42 FuseSoC cores** organized into 10 categories. See **[COMPONENTS.md](COMPONENTS.md)** for the full table of core names, versions, RTL/testbench status, and descriptions.

| Category | FuseSoC Library | Highlights |
| --- | --- | --- |
| **Arithmetic** | `arith` | Binary↔Gray converter, unsigned adder trees (comb & pipelined), multi-input unsigned minimizer trees |
| **CDC** | `cdc` | 1-bit & multi-bit synchronizers, registered Gray synchronizer, 2-phase data CDC (plain & handshake), pulse synchronizer with feedback overload detection |
| **Datapath** | `dpath` | Multi-mode handshake skid buffer, parameterized shift registers (CE, sync clear, tapped outputs, CE chains) |
| **FIFO** | `fifo` | Synchronous (`hs_fifo_sfifo`) and Asynchronous (`hs_fifo_afifo`) FIFOs with packet/drop/peek/output-reg options + UVM & SVA testbenches |
| **Interface** | `bus` | AMBA AXI5-Full, AXI5-Lite, and AXI4-Stream SV interfaces with SVA checks, shared typedef package, and wire↔interface adapters |
| **Math** | `math` | Compile-time & simulation math utility functions (`ceil_div`, `is_pow2`, `ceil_to_nxt_pow2`, `gcd`, `lcm`, `hamming_dist`, etc.) |
| **Memory** | `mem` | Single-port, simple dual-port (1-clk & 2-clk), true dual-port, and async-read RAM inference wrappers |
| **Unit** | `unit` | Parameterized DFF primitives (reset/no-reset, CE, sync clear), edge detector, async-assert / sync-release reset synchronizer |
| **Infrastructure** | `infra` | Global compatibility header (`hs_ifr_global.svh`) and common integer/enum typedef packages |
| **Verification** | `verify` | Reusable SystemVerilog verification utilities (lambda classes and functional helpers) |

### Naming Convention

All FuseSoC cores follow the VLNV format:

```text
hasunosora:<category>:<component_name>:<version>
```

For example: `hasunosora:fifo:afifo:1.0`, `hasunosora:dpath:skid_buffer:1.0`, `hasunosora:cdc:syncer_gray:1.0`.

---

## Quick Start

### 1. Add as a FuseSoC Library

Install [FuseSoC](https://fusesoc.readthedocs.io/) and register this repository as a library:

```bash
git clone https://github.com/hasu-ic-club/hasunosora-hdl-infra.git
fusesoc library add hasunosora-hdl-infra ./hasunosora-hdl-infra/proj
```

Verify that all cores are discovered:

```bash
fusesoc core list | grep hasunosora
```

Or inspect cores directly from the repository root without adding a global library:

```bash
fusesoc --cores-root=proj core list
```

### 2. Depend on Components in Your `.core` File

Add only the components you need to your project's FuseSoC `.core` descriptor:

```yaml
CAPI=2:
name: myorg:myproj:top:0.1.0

filesets:
  rtl:
    depend:
      - ">=hasunosora:fifo:afifo:1.0"
      - ">=hasunosora:dpath:skid_buffer:1.0"
    files:
      - rtl/my_top.sv
    file_type: systemVerilogSource
```

### 3. Instantiate Using Generic SystemVerilog Types

Because data-bearing modules are parameterized by `type`, you can pass custom packed structs directly without manual bit-packing:

```systemverilog
import hs_ifr_misc_typedefs_pkg::*;

typedef struct packed {
    logic [31:0] payload;
    logic [3:0]  keep;
} beat_t;

hs_fifo_afifo #(
    .DATA_TYPE     (beat_t   ),
    .SYNC_STAGE    (2        ),
    .FIFO_DEPTH    (32       ),
    .EN_LAST_SIGNAL(BOOL_TRUE),
    .EN_OUTPUT_REG (BOOL_TRUE)
) u_afifo 
(
    .src_clk       (src_clk    ),
    .src_aresetn   (src_aresetn),
    .dst_clk       (dst_clk    ),
    .dst_aresetn   (dst_aresetn),

    .wvalid        (s_valid    ),
    .wready        (s_ready    ),
    .wdata         (s_beat     ),
    .wlast         (s_last     ),
    .wdrop         (1'b0       ),
    .walmost_full  (           ),
    .wlevel        (           ),

    .rvalid        (m_valid    ),
    .rready        (m_ready    ),
    .rdata         (m_beat     ),
    .rlast         (m_last     ),
    .ralmost_empty (           ),
    .rlevel        (           )
);
```

### 4. Run Verification & Lint

Components with Cocotb testbenches can be verified directly via `pytest` (using Verilator or Cadence Xcelium) or standalone `fusesoc run`. See **[Verification & Testing](#verification--testing)** for full setup and usage instructions.

```bash
uv sync
uv run pytest
```

---

## Verification & Testing

The repository includes a Pytest-driven verification and static lint suite (`test/`) built on **FuseSoC + Edalize Flow API + Cocotb 2.0**, supporting both open-source tools (**Verilator**, **Slang**, **Verible**) and commercial toolchain (**Cadence Xcelium**, **Synopsys VCS**).

### 1. Environment Setup

Install the Python verification dependencies (requires Python `>= 3.10`):

```bash
# Recommended: uv
uv sync

# Or standard pip inside a virtual environment
pip install -e .
```

External EDA tools expected in `PATH`:
- **Simulation**: `verilator` (default, `>= 5.x`), `xrun` (Cadence Xcelium), `vcs` (Synopsys VCS).
- **Static Lint**: `slang`, `verilator`, and `verible-verilog-lint` (missing linters are automatically skipped with a reason).

### 2. Running with Pytest

```bash
# Run the full suite (static lint + all Cocotb simulations on Verilator)
uv run pytest

# Run static lint only (Slang, Verilator, Verible)
uv run pytest -m lint
uv run pytest -m lint --lint-tools=slang,verilator

# Run Cocotb simulations only
uv run pytest -m sim

# Filter by category, module, or parameter substring
uv run pytest test/test_sim.py -k "arith"
uv run pytest test/test_sim.py -k "unit/dff and 128"

# Switch simulator backend to Cadence Xcelium or Synopsys VCS
uv run pytest -m sim --tool=xcelium
uv run pytest -m sim --tool=vcs

# Choose a stimulus profile (defined in test/sim_config.yaml: default, quick, long)
uv run pytest -m sim --profile=quick

# Override RNG seed, randomized cycle count, or per-test options
uv run pytest -m sim --seed=12345 --cycles=128
uv run pytest -m sim --seed=random --sim-opt async_reset_prob=0.2

# Dump waveforms (auto-selects format per simulator, saved under build/pytest/)
#   verilator -> dump.vcd   | xcelium -> ida.db (fallback: waves.shm) | vcs -> waves.fsdb (fallback: waves.vpd)
uv run pytest test/test_sim.py -k "unit/sedge_det" --waves
uv run pytest test/test_sim.py -k "arith/multi_in_uadder_pipe" --tool=xcelium --waves
uv run pytest test/test_sim.py -k "arith/multi_in_uadder_pipe" --tool=vcs --waves

# Explicitly select a waveform format (automatically implies --waves)
uv run pytest test/test_sim.py -k "unit/sedge_det" --wave-format=fst
uv run pytest test/test_sim.py -k "unit/sedge_det" --tool=xcelium --wave-format=shm
uv run pytest test/test_sim.py -k "unit/sedge_det" --tool=vcs --wave-format=vpd

# Run a custom declarative parameter manifest
uv run pytest test/test_sim.py --cases proj/unit/dff/tb/cases.yaml
```

#### Pytest CLI Options

| Option | Default | Description |
| --- | --- | --- |
| `--tool` | `verilator` | Simulator backend passed to FuseSoC/Edalize (`verilator`, `xcelium`, `vcs`, ...) |
| `--profile` | `default` | Stimulus profile from `test/sim_config.yaml` (`default`, `quick`, `long`) |
| `--seed` | *(from config)* | Global RNG seed (integer or `random`) propagated to all Cocotb tests |
| `--cycles` | *(from config)* | Override `random_cycles` for randomized stimulus tests |
| `--sim-opt KEY=VALUE` | *(none)* | Repeatable simulation config override (e.g. `async_reset_prob=0.2`) |
| `--waves` | `false` | Enable waveform dumping (`vcd` for Verilator, `ida`/`shm` for Xcelium, `fsdb`/`vpd` for VCS) |
| `--wave-format` | `auto` | Explicit format override (`vcd`, `fst`, `ida`, `shm`, `fsdb`, `vpd`); implies `--waves` |
| `--lint-tools` | `slang,verilator,verible` | Comma-separated linters enabled for `test/test_lint.py` |
| `--sim-config` | `test/sim_config.yaml` | Path to global simulation configuration YAML |
| `--cases` | *(auto-discovered)* | Comma-separated path(s) to custom `cases.yaml` manifest(s) |

### 3. Running a Single Core Standalone via FuseSoC

Every Cocotb-enabled core also exposes `lint` and `sim` targets directly through FuseSoC:

```bash
# Static Verilator lint for a single core
uv run fusesoc --cores-root=proj run --target=lint hasunosora:arith:multi_in_uadder_pipe

# Standalone Cocotb simulation with Verilator (override parameters directly)
PYTHONPATH=proj/arith/multi_in_uadder_pipe/tb:test \
  uv run fusesoc --cores-root=proj run --target=sim hasunosora:arith:multi_in_uadder_pipe \
  --tool=verilator --DATA_WIDTH=32 --INPUT_NUM=5 --PIPE_INSERT_INTERVAL=2 --EN_INPUT_REG=1

# Standalone Cocotb simulation with Cadence Xcelium
PYTHONPATH=proj/unit/dff/tb:test \
  uv run fusesoc --cores-root=proj run --target=sim hasunosora:unit:dff \
  --tool=xcelium --DATA_WIDTH=64 --RESET_VAL=hA5A55A5A_12345678
```

Components with legacy UVM testbenches (`hs_fifo_sfifo` and `hs_fifo_afifo`, targeting Cadence Xcelium) can be launched directly as well:

```bash
fusesoc --cores-root=proj run --target=sim hasunosora:fifo:sfifo
```

For details on the verification framework layout, `cases.yaml` schema, `.core` target templates, and cross-simulator Cocotb conventions, see **[test/README.md](test/README.md)**.

---

## Repository Layout

```text
hasunosora-hdl-infra/
├── proj/                     # FuseSoC cores organized by <library>/<name>/
│   ├── arith/                # Arithmetic primitives (gray convert, adders, minimizers)
│   ├── bus/                  # AMBA interfaces, typedef packages, and wire-to-if bridges
│   ├── cdc/                  # Clock-domain crossing synchronizers and handshakes
│   ├── dpath/                # Datapath primitives (shift registers, CE chains, skid buffer)
│   ├── fifo/                 # Synchronous and asynchronous FIFOs (RTL, constraints, TB)
│   ├── infra/                # Global compatibility header & shared typedef packages
│   ├── math/                 # Compile-time math helper package
│   ├── mem/                  # Parameterized RAM primitives (SPRAM, SDPRAM, DPRAM, TDPRAM)
│   ├── tb/                   # Shared simulation-only testbench helper packages
│   ├── unit/                 # Basic building blocks (DFF variants, edge detector, reset sync)
│   └── verify/               # Verification utility packages (lambda & functional helpers)
├── test/                     # Pytest verification & static lint framework (hs_test)
├── COMPONENTS.md             # Full component catalog (versions, RTL/TB status)
├── LICENSE                   # Apache License, Version 2.0
├── LICENSE.SHL-2.1           # Solderpad Hardware License, Version 2.1
└── README.md
```

---

## Tool Compatibility & Macros

Every RTL file includes `proj/infra/include/include/hs_ifr_global.svh`, which provides four lightweight macros to balance strict modern SystemVerilog hygiene with compatibility across simulators and synthesis tools:

| Macro | Default Expansion | Override Switch | Purpose |
| --- | --- | --- | --- |
| `` `DEFAULT_NETTYPE `` | `` `default_nettype none `` | `+define+USE_DEFAULT_NETTYPE_WIRE` | Catches undeclared implicit nets at compile time. Switch to `wire` if a tool or third-party IP in the same compilation unit requires it. |
| `` `GENERATE_START `` / `` `GENERATE_END `` | *(empty)* | `+define+USE_EXPLICIT_GENERATE` | Expands to `generate` / `endgenerate` for legacy tools that do not allow implicit generate blocks. |
| `` `LP_MODULE `` | `localparam` | `+define+DONT_USE_LOCALPARAM_ON_MODULE` | Expands to `parameter` for older tools that reject `localparam` inside the module `#(...)` header. |
| `` `ASYNC_REG_HINT `` | `(* ASYNC_REG = "TRUE" *)` | `+define+ASYNC_REG_HINT=...` | Marks metastability synchronizer flip-flops for synthesis/place-and-route; redefine to match non-Xilinx tool syntax if needed. |

---

## FPGA Timing Constraints

For Xilinx/Vivado flows, FuseSoC automatically attaches scoped constraints (`tool_vivado ? (xdc)` and `tool_vivado ? (xtcl)`) for CDC-sensitive components:

- `hs_cdc_syncer`: Sets `ASYNC_REG TRUE`, `SHREG_EXTRACT NO`, and `set_false_path` on standalone 1-bit synchronizer inputs.
- `hs_cdc_syncer_gray`: Constrains registered Gray-code crossings with both `set_max_delay -datapath_only` and `set_bus_skew` bounded by `min(T_src, T_dst)`.
- `hs_cdc_2phase` & `hs_cdc_2phase_handshake`: Constrains multi-bit data transfer registers with `set_max_delay -datapath_only`.
- `hs_fifo_afifo`: Combines `hs_cdc_syncer_gray` constraints with a `set_max_delay -datapath_only` bound on Distributed RAM / FF async read paths.
- `hs_unit_sync_areset`: Sets `ASYNC_REG TRUE`, `SHREG_EXTRACT NO`, and `set_false_path` on asynchronous `CLR`/`PRE` pins.

Each companion Tcl script scopes its XDC to the target module via `SCOPED_TO_REF` (and sets `PROCESSING_ORDER LATE` whenever clock periods must be queried after user clock creation).

---

## Contributing

We warmly welcome contributions from beginners, students, and experienced IC/FPGA engineers alike!

### Ways to Help

- **Verification & Testbenches**: Add **Cocotb** (Verilator / Icarus / GHDL-free SV flows) or **UVM / SVA** testbenches for modules currently marked `-` in [COMPONENTS.md](COMPONENTS.md).
- **Documentation**: Write usage guides, timing diagrams, and parameter references to populate the `Doc` column in [COMPONENTS.md](COMPONENTS.md).
- **Multi-Vendor Constraints**: Add SDC / synthesis constraint templates for Intel/Altera Quartus, Lattice, Gowin, or open-source ASIC/FPGA flows (Yosys, OpenLane).
- **Bug Reports & Fixes**: Found an edge case, CDC hazard, lint warning, or synthesis issue? Please open an issue or PR!
- **New Building Blocks**: Arbiters, width converters, CRC/LFSR generators, AXI interconnects, or other general-purpose RTL blocks.

### Contribution Workflow

1. Fork the repository and create a feature/fix branch from `main`.
2. Follow the existing file header, naming convention (`hs_<category>_<name>.sv`), and macro usage (`hs_ifr_global.svh`).
3. Keep FuseSoC `.core` dependencies, version numbers, and [COMPONENTS.md](COMPONENTS.md) in sync with your changes.
4. Open a Pull Request describing what was changed and how it was tested (simulation, lint, or synthesis).

If you are new to open-source RTL or unsure where to start, feel free to open a GitHub Issue or Discussion — we are happy to help!

### AI-Assisted Development

This repository actively uses AI agents to assist with verification, documentation, and code review. All AI-generated changes and contents are is thoroughly reviewed, understood, and tested by the maintainers prior to merging. Contributors are welcome to use AI tools as well, provided they review, understand, and verify all submitted artifacts.

---

## Acknowledgements

Parts of the FIFO and handshake pipeline designs were inspired by the excellent VHDL implementations in [hdl-modules/hdl-modules](https://github.com/hdl-modules/hdl-modules), re-architected and extended in SystemVerilog for this library. The license of `hdl-modules/hdl-modules` library is [BSD-3-Clause](https://github.com/hdl-modules/hdl-modules/blob/main/license.txt).

## License

Unless otherwise noted, all hardware designs, RTL sources, constraints, and scripts in this repository are licensed under the **Solderpad Hardware License, Version 2.1** (`Apache-2.0 WITH SHL-2.1`).

- See [LICENSE.SHL-2.1](./LICENSE.SHL-2.1) for the Solderpad Hardware License v2.1 terms.
- See [LICENSE](./LICENSE) for the underlying Apache License, Version 2.0 terms.

At your option, you may also treat this work as licensed under the standard Apache License, Version 2.0.
