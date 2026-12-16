# Raw Y2 sources

Y2 `a58eefc31e22141574b6f20c6a5748151c6d79f1`

Y3 CLI SHA256 `8af2ac0ae7f6573da036b7388a33ae722229435353d363c8f76960c75d607b2a`

Y2 JSONL SHA256 `de2a1de6c4c9e2973ea40cec4ed3a8215a67d12ef273aecfc2291be3f5b70988`

4 workers, 15 s per command

| group | inputs | typed | exit 0 | normal | stdout match | diagnostic match | contract |
|---|---:|---:|---:|---:|---:|---:|---:|
| runtime | 128 | 102 | 91 | 91 | 72 | 24/28 | 96/128 |
| runtime without fixtures | 101 | 75 | 66 | 66 | 50 | 22/26 | 72/101 |
| runtime with Y2 fixtures | 27 | 27 | 25 | 25 | 22 | 2/2 | 24/27 |
| examples | 34 | 28 | 28 | 28 | 24 | – | – |

Y2 expect_contents checks matched 20/20.

Normal counts successful positive commands. Exact stdout also requires a reference. Negative commands are scored separately against both streams. Contract checks the exit status, specified streams and final file contents.

Y2 examples ok 30, timeout 4
- `examples/clock_effect_direct_repro.yu` (ok, native clock)
- `examples/clock_effect_field_repro.yu` (ok, native clock)
- `examples/yumark_effectful_injection_capstone.yu` (ok, native clock)
- `examples/yumark_static_vocab_poc.yu` (timeout)
- `examples/yumark_typed_static_vocab_poc.yu` (timeout, native clock)
- `examples/yumark_typed_structure_poc.yu` (timeout, native clock)
- `examples/yumark_value_model_poc2.yu` (timeout)
