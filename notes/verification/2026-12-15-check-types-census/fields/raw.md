# Raw Y2 sources

Y2 `a58eefc31e22141574b6f20c6a5748151c6d79f1`

Y3 CLI SHA256 `74fbe1ed9982f9762a28982335eec06f14c196d2591eaf667ce4fc654c20f4ca`

Y2 JSONL SHA256 `d19e5ff189b7c56ee4e9c5ecffa348ab264113f2dfb07349f9a818555833087c`

4 workers, 15 s per command

| group | inputs | typed | exit 0 | normal | stdout match | diagnostic match |
|---|---:|---:|---:|---:|---:|---:|
| runtime | 128 | 74 | 65 | 65 | 49 | 22/28 |
| runtime without fixtures | 101 | 74 | 65 | 65 | 49 | 22/26 |
| runtime with raw placeholders | 27 | 0 | 0 | 0 | 0 | 0/2 |
| examples | 34 | 26 | 26 | 26 | 22 | – |

Normal counts successful positive commands. Exact stdout also requires a reference. Negative commands are scored separately against both streams.

Y2 examples ok 30, timeout 4
- `examples/clock_effect_direct_repro.yu` (ok, native clock)
- `examples/clock_effect_field_repro.yu` (ok, native clock)
- `examples/yumark_effectful_injection_capstone.yu` (ok, native clock)
- `examples/yumark_static_vocab_poc.yu` (timeout)
- `examples/yumark_typed_static_vocab_poc.yu` (timeout, native clock)
- `examples/yumark_typed_structure_poc.yu` (timeout, native clock)
- `examples/yumark_value_model_poc2.yu` (timeout)
