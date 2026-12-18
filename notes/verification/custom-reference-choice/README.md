# Choosing a custom reference

Run these end-to-end cases with the freshly built CLI:

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang
python3 notes/verification/custom-reference-choice/check.py target/release/yulang
```

The cases check that selecting a custom reference does not execute its
`run`, and that reads and writes use the captured value of the selected
arm. They also cover aliases, products, continuation resumption, and
implicit versus explicit conversion of the selected reference's contents.
The flat chains exercise different arm counts, not a timing threshold.
The mixed cell/custom case checks that reads select the correct side
without writing to the cell. Its baseline still rejects the selection.

To reproduce the original behavior with a separately built baseline
binary, pass that binary and `--baseline`. Baseline mode checks exit
statuses only; normal mode checks exit statuses and output.
