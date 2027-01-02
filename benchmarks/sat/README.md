# Native SAT benchmark

The [Lean driver](../../SATBenchmark.lean) compares the original
`Binary.validate` and `Compact.bounded` with `Compact.Linear.validate`
and `Compact.Linear.bounded`. All four functions include the instrumentation
used by the Lean clock theorems.

## Reproduce on Linux

Use the repository root, the pinned Lean 4.36.0 toolchain on PATH, GNU
coreutils and sed, and Python 3.11 or later. Pick a free output directory
and an available CPU, or omit the affinity option.

```sh
bench=$(mktemp -d)
bash benchmarks/sat/build.sh "$bench/satBench"
python3 benchmarks/sat/run.py "$bench/satBench" benchmarks/sat/results --verify
python3 benchmarks/sat/run.py "$bench/satBench" "$bench/fresh" --cpu 3
```

The native build uses temporary copies and Lean's C backend with
`leanc -O3`. It omits the permutation theory from SATPadding and supplies
locally checked proof lemmas in place of Mathlib conveniences. The two
edits to downstream modules affect proof terms only. The validators,
producers and clocks use the repository implementations. This standalone
build keeps the memory baseline independent of the Mathlib import graph.
The ordinary repository audit still checks the unmodified full modules.
CI compares the full-import and standalone smoke outputs for all nine
case families, replays the native model checks on the full matrix, and
recomputes the summaries from the recorded samples. Timing is descriptive.
CI imposes no wall-clock or memory threshold.

## Recorded run

Measured on 2027-01-02 at AEC revision
`1b8f5e11f2360cd9b97d7afefb52d70ddd63f315` with the driver in this
change. The host was a shared Linux 6.18.64 x86-64 VM reporting an AMD
EPYC 9V74. Workers were restricted to logical CPU 3, without exclusive
access. Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
bundled Clang 23.1.1 and Python 3.12.16 were used.
The measured executable and a clean rebuild had the same SHA-256 digest,
`e98a1f69e9209d39337578f4b4a96132457e2677263ed16b02594502e8e450b5`.

- [Raw samples](results/samples.csv) contain 360 batches. Each of the
  20 cases has nine paired rounds with a fresh process per arm. The
  case order is shuffled with seed 26 and the first arm alternates.
- [Summaries](results/summary.csv) give the median and inclusive quartiles
  of per-call nanoseconds across the nine batches. Compare the two medians
  within a case. Small differences with overlapping spreads are inconclusive.
- Each worker constructs the input and prepares its fixed cap outside the
  timer. It runs one call for memory, then doubles the batch size from one
  until a calibration batch spans at least 20 ms. The next batch with that
  size is recorded using `IO.monoNanosNow`. Times include the IO reference
  read, indirect call, result release and clock checksum. They exclude
  process startup, calibration, grade checks and comparison with the other
  arm. The native loop reads a closure from an IO reference on every
  iteration. The clock sum must match the single-call clock times the
  number of iterations. Heartbeat deltas include loop overhead and are
  runtime counters, with no conversion to bytes or proof steps.
- Linux `VmHWM` is read after input setup and immediately after the first
  call, before calibration. `peak_KiB` is the median second reading.
  `growth_KiB` is the median of within-process differences. Process peaks
  include startup, the runtime, input, stack and allocator. Already reserved
  memory and page granularity can hide allocation. Zero growth means the
  previous peak was not exceeded. These measurements cannot resolve live
  heap usage, total allocated bytes or the cost of a single abstract cell.

## Inputs and comparisons

| Case | Meaning of the CSV parameter n |
|---|---|
| validate-wide, pad-wide | n occurrences of variable zero in one clause. Count one is stored in n+1 bits. Padding requests zero pairs. |
| validate-narrow, pad-narrow | Same repeated references with a one-bit count. |
| validate-full | n references of width 12, each one below the 12-bit all-ones count. |
| validate-sparse | One reference and an n+1 bit count representing one. |
| pad-pairs | Empty CNF, request and cap both 2^n pairs. |
| pad-invalid | Truncated source, request and cap both 2^n pairs. |
| pad-refuse | Empty CNF, request 2^(n+1) pairs and cap 2^n. |

The CSV parameter varies by family. The size argument to the AEC grade
is always `source_bits + request_bits`. The validator starts from a parsed
tree. The capped producer starts from source and request bits. All original
and optimized outputs must compare equal, including tags and payloads.
The separate check process verifies the expected verdict for every case.

For validators, `floor` and `ceiling` are the bounds from
`validation_cost` and `validate_linear`. Producer rows use response length
as a floor and `compactCost` or `Linear.timeBudget` as a ceiling. The driver
also checks both tight successful-run intervals and the exact payload length.
For each producer row, the actual model charges for the response, replay
and workspace are paired with their grade limits. Replay adds the expected
wire comparison to the producer clock. Workspace adds the buffered
response length to the producer clock. The auxiliary evidence is empty.
These are deterministic charges from the formal model. No replay wall
time is included. See the [distillation](../../DISTILLATION.md#how-do-the-sat-clocks-compare-with-native-execution)
for the main results and limits.
