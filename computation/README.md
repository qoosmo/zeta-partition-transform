# PPZ reproducibility experiments

Rust 1.100.1 and PARI/GP 2.17.2 were used on Linux x86-64.
Install Rust and PARI/GP (macOS: `brew install rust pari`). From this directory:

```sh
cargo test --offline
cargo run --offline --release
PPZ_PREC=120 cargo run --offline --release
```

No Rust crates are required. `GP=/path/to/gp` overrides the executable.
The program uses the GP output as independent input; it checks all rows,
process output and the END marker. The optional positional argument takes
a saved CSV oracle instead of launching GP:
```sh
cargo run --offline --release -- results/oracle-80.csv
```
The oracle's 80-digit reference values are converted to f64 for Rust
comparison; the integer comparisons are exact for the stated bounds.
The experiments use the rational kernel (even for ideal-indexed
products), not the general Dedekind seed. Correlation checks use a
finite-support truncation at 64. No numerical result is a proof.
See Chapter 11 for data and limitations.

A negative replay (expected to exit nonzero):
```sh
sed '1s/^C,1,[^,]*/C,1,99/' results/oracle-80.csv > /tmp/ppz-bad.csv
cargo run --offline --release -- /tmp/ppz-bad.csv
```
