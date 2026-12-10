# Component Verification Guide (`test/`)

Verification and static lint in **`hasunosora-hdl-infra`** are powered by [`hasunosora-hdl-test-tools`](https://github.com/hasu-ic-club/hasunosora-hdl-test-tools) (`hs_test`).

This directory only holds repository-level entry and configuration files:

- [`test_ip.py`](test_ip.py) — Pytest entry point importing `pytest_generate_tests`, `test_core_lint`, and `test_sim` from `hs_test.suites` (auto-discovers `flow: lint` targets and `cases.yaml` manifests under `proj/`).
- [`sim_config.yaml`](sim_config.yaml) — Global stimulus defaults and named regression profiles (`default`, `quick`, `long`).

For environment setup and Pytest CLI options, see the root **[README.md](../README.md#verification--testing)**. For runner internals, waveform scripts, or extending simulator support, refer to [`hasunosora-hdl-test-tools`](https://github.com/hasu-ic-club/hasunosora-hdl-test-tools).

---

## Adding Verification for a Component

Every component lives under `proj/<library>/<name>/`. To enroll a core into static lint (Slang, Verilator, Verible using [`.rules.verible_lint`](../.rules.verible_lint)) and multi-simulator Cocotb simulation, add four pieces:

### 1. Create the Simulation Wrapper (`tb/hs_<lib>_<name>_tb_wrap.sv`)

Wrap the DUV (instance name `DUV`) to bridge SystemVerilog features that cannot cross VPI or `vlogparam` boundaries directly:

- Translate `type` parameters (e.g., `DATA_TYPE`, `AUX_DATA_TYPE`) and `enum` parameters (e.g., `bool_e`) from integer/string `vlogparam`s.
- Flatten unpacked array ports into packed vectors (`din_flat`) for uniform VPI access across simulators.
- Export elaboration-time dimensions or derived constants (e.g., `tb_input_num`, `tb_latency`) as `output logic [31:0]` ports so Cocotb reads the exact compiled configuration regardless of whether it was launched via Pytest or standalone `fusesoc run`.

### 2. Write the Cocotb Testbench (`tb/cocotb_hs_<lib>_<name>.py`)

Use plain module stems (`cocotb_<module>`) so folder names starting with digits (e.g., `proj/cdc/2phase/`) remain valid Python imports (`PYTHONPATH` is automatically prepended with `tb/`).

```python
import cocotb
from hs_test.cocotb_utils import read_uint, reset_async_low, settle, start_clock
from hs_test.sim_config import get_sim_config


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_<lib>_<name>.randomized_stream")
    cocotb.log.info(
        "hs_<lib>_<name> randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )
    ...
```

### 3. Declare the Parameter Matrix (`tb/cases.yaml`)

`hs_test` supports orthogonal `matrix:` expansion (Cartesian product), `exclude:` filters, explicit `cases:` entries, and parameterless defaults:

```yaml
core: hasunosora:<library>:<name>

matrix:
  DATA_WIDTH: [8, 32]
  INPUT_NUM: [3, 8]

exclude:
  - {DATA_WIDTH: 32, INPUT_NUM: 8}

cases:
  - id: wide64_custom
    params: {DATA_WIDTH: 64, INPUT_NUM: 5}
    sim: {random_cycles: 32}
```

- If both `matrix` and `cases` are omitted, a single `default` case with empty `params` is emitted.
- Precedence for stimulus settings (`SimConfig`): `sim_config.yaml defaults` < `--profile` < per-case `sim:` < CLI (`--sim-opt`, `--seed`, `--cycles`).

### 4. Expose `lint` and `sim` Targets in the `.core` File

Add `tb_cocotb`, `parameters`, `lint`, and `sim` using the Edalize Flow API:

```yaml
filesets:
  rtl:
    ...
  tb_cocotb:
    files:
      - tb/hs_<lib>_<name>_tb_wrap.sv
    file_type: systemVerilogSource

parameters:
  DATA_WIDTH:
    datatype: int
    default: 16
    description: Data bit width
    paramtype: vlogparam

targets:
  default: &default
    filesets:
      - rtl

  lint:
    <<: *default
    description: Static RTL lint via Verilator
    flow: lint
    flow_options:
      tool: verilator
      verilator_options:
        - -Wall
        - -Wno-PINCONNECTEMPTY
    toplevel: hs_<lib>_<name>   # Omit for package-only cores

  sim:
    <<: *default
    description: Multi-simulator Cocotb verification
    filesets_append:
      - tb_cocotb
    flow: sim
    flow_options:
      tool: verilator
      cocotb_module: cocotb_hs_<lib>_<name>
      verilator_options:
        - --timing
        - -Wall
        - -Wno-PINCONNECTEMPTY
      xrun_options:
        - -timescale
        - 1ns/1ps
      vlogan_options:
        - -timescale=1ns/1ps
      vcs_options:
        - -timescale=1ns/1ps
    parameters:
      - DATA_WIDTH
    toplevel: hs_<lib>_<name>_tb_wrap
```

---

## Cross-Simulator Portability Conventions

Testbenches target **Verilator**, **Cadence Xcelium**, and **Synopsys VCS**. The conventions below keep tests portable across all three backends:

| Topic | Convention | Rationale |
| --- | --- | --- |
| **Top-level wrapper ports** | Use 4-state packed `logic` / `logic [W-1:0]` vectors. | Xcelium VPI rejects top-level 2-state `int` / `longint` ports (`VPI CANTIT`), and unpacked arrays differ across VPI backends. |
| **Reading compiled params** | Export `output logic [31:0] tb_*` from the wrapper; call `await settle()` before reading at `t=0`. | Verilator VPI does not expose `vpiParameter`, and 4-state simulators need one delta step to settle `assign` outputs at `t=0`. |
| **Wide (>32-bit) hex params** | Depend on `>=hasunosora:tb:param_pkg:1.0` and pass `"h..."`-prefixed strings (e.g., `"hA5A5_1234_..."`). | `datatype: int` truncates >32-bit values in Verilator; Xcelium strips quotes on bare `"0"`/`"0x..."` strings in `xrun.f` and rejects SV `string.len()` in constant functions. |
| **Timing & reset** | Use event-driven triggers (`RisingEdge`, `ReadOnly`, `settle()`) rather than fixed `Timer` delays. | Keeps timing deterministic across 2-state/4-state simulators and arbitrary clock periods. |
| **Randomization** | Derive RNGs via `cfg.make_rng("<unique_tag>")` and log `seed`/`cycles` at test start. | Makes randomized runs reproducible across invocations and Python processes (`blake2b`-derived seeds). |
| **4-state X/Z checks** | Use `read_uint(sig)` (asserts `is_resolvable`). | Surfaces uninitialized registers and X-propagation bugs on Xcelium/VCS that 2-state Verilator masks. |
| **Timescale & waveforms** | Configure timescale in `.core` files and drive waveforms externally via `--waves`. | Keeps RTL and wrappers free of simulator-specific directives (`timescale`, `$fsdbDump*`, `$shm_*`). |
| **Coding & header style** | Include standard `+FHDR` headers (`Apache-2.0` for Python/YAML, `Apache-2.0 WITH SHL-2.1` for SV), PEP 8 (`<= 100` cols), POSIX EOF newline, and name the instance `DUV` / `duv`. | Matches repository lint and formatting conventions. |

---

## Verifying Your Changes

Run lint and simulation checks for modified components before opening a Pull Request:

```bash
# Static lint across all enrolled cores
uv run pytest -m lint

# Simulation for your module
uv run pytest -m sim -k "<library>/<name>"
uv run pytest -m sim -k "<library>/<name>" --tool=xcelium --profile=quick
uv run pytest -m sim -k "<library>/<name>" --tool=vcs --profile=quick
```
