# Raw Y2 sources

Y2 `a58eefc31e22141574b6f20c6a5748151c6d79f1`

Y3 CLI SHA256 `96093d5d0b09379afe0442df9207398a9957292140551f84f9676ddf64ea0375`

Y2 JSONL SHA256 `d19e5ff189b7c56ee4e9c5ecffa348ab264113f2dfb07349f9a818555833087c`

4 workers, 15 s per command

| group | inputs | typed | exit 0 | normal | stdout match | diagnostic match | contract |
|---|---:|---:|---:|---:|---:|---:|---:|
| runtime | 128 | 101 | 90 | 90 | 71 | 24/28 | 95/128 |
| runtime without fixtures | 101 | 74 | 65 | 65 | 49 | 22/26 | 71/101 |
| runtime with Y2 fixtures | 27 | 27 | 25 | 25 | 22 | 2/2 | 24/27 |
| examples | 34 | 27 | 27 | 27 | 23 | – | – |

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
