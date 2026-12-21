# 通常 CLI の実行器選択と継続の計測

2026-12-22。対象は `d820d82f7e` に統合した [レジスタ実行器](../design/2026-12-22-cps-runtime.md)。
[通常の CLI](../../tools/continuations/cps/README.md) で対応する実行器を一度だけ選ぶ。
従来の Script と比較し、再帰や継続の再開で得られる短縮と、短い入力での変換費用を切り分けた。

## 結果

- 22 入力の実行単体では全てで新実行器の中央値が小さかった。コンパイル込みでは
  13 入力で小さく、9 入力で大きかった。範囲が重なる小差には優劣を付けない。
  変換できた入力を選んだ計測であり、対象外の判定費用や全言語の平均は測っていない。
- 多重再開の `mshot` は一度捕捉して 10,000 回再開する。実行単体で 1.55 倍、
  コンパイル込みで 1.37 倍。`reenter` は 10,000 回の要求を全てその場で再開し、
  継続の退避は 0 回。分岐する `branch` は 255 回捕捉し、510 回再開した。
- 保護のない経路は操作ごとの先頭を定数時間で参照する。保護があれば通過した設置と
  境界の数に応じて走査する。一般の捕捉と再開の費用は保存・復元する値とフレームに
  依存する。`search` では要求 30,002 回のうち 10,001 回で走査し、
  60,006 スロットを保存し 60,000 スロットを復元した。
- `fib` の 150,049 呼出しと `count` の 32,000 末尾呼出しは直接実行した。
  `loop` の 10,000 要素はまとめて処理する経路に入り、ここでの 102 倍を一般の
  継続に外挿できない。短い `multi` では実行単体は 2.75 µs から 1.72 µs になっても、
  コンパイル込みで 248 µs から 348 µs に増えた。小さなスクリプトの変換費用が残る。

## 再現条件

Intel Core i7-12700、WSL2 Linux 6.18.58.1、rustc 1.100.1、release、mimalloc。
[計測器](../../crates/yu-core/examples/cps_compare.rs) は標準環境を一度構築し、
深さ 65,536 で同じ入力を同一プロセス内で交互に実行する。
従来側は `Script::run_with_host` と `Host::Preview`、新実行器は `Program::run_to` を使い、
出力先はメモリ。毎回出力バイト列を照合する。コンパイル込みは `Prelude::run_selected` で
通常 CLI と同じ宣言分割、検査、実行、後続検査を行い、選択された実行器も照合する。
プロセス起動・ファイル読み込み・標準環境の初期化・カウンター取得は時間に含めない。

```bash
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-target}"
cargo build --locked --release -p yu-core --features cps-experiment --example cps_compare --bin yulang --lib
files=(
  tools/continuations/cps/workloads/{fib,count,lists,fmap,loop,branch,mshot,reenter,search,pending,state}.yu
  tools/continuations/cps/examples/{multishot,multi,protected,repeated}.yu
  examples/playground/{tour,config,string-match,error-wrap,polymorphic-depth,recursive-lists}.yu
  examples/14_orthogonal_regression.yu
)
time taskset -c 3 timeout 100 "$CARGO_TARGET_DIR/release/examples/cps_compare" 9 "${files[@]}"
```

各経路 1 回の予熱後、遅い側の予熱から約 20 ms 分の反復数を決め、両経路で同じ回数を使う。
9 組の実行順を交互に入れ替えた。表の時間は 1 回あたりの µs で中央値 [最小,最大]。
倍率は従来の中央値を新実行器の中央値で割った値。

最終比較は 1 プロセス、9.254 秒。研究中に変換費用、割り当て、再開方式を切り分けるため
承認を得て計測枠を拡大した。途中の比較 16 回を含む時間計測は 17 プロセス、計 52.349 秒。
別に割り当ての観察 12 回と原因調査 2 回を含め、計 31 プロセス。観察を含めた総所要時間は
記録が揃っていない。下表は最終比較だけを使った。

### 実行単体

| 入力 | 反復数 | 従来 | 新実行器 | 倍率 |
| --- | ---: | ---: | ---: | ---: |
| `fib.yu` | 3 | 6890.982 [6812.711,7145.510] | 3661.672 [3610.418,4136.916] | 1.882 |
| `count.yu` | 19 | 1076.678 [1069.423,1152.465] | 511.108 [504.887,519.096] | 2.107 |
| `lists.yu` | 20 | 1091.124 [1026.083,1128.763] | 343.676 [331.974,380.740] | 3.175 |
| `fmap.yu` | 318 | 63.938 [60.581,74.734] | 13.255 [12.121,14.187] | 4.824 |
| `loop.yu` | 35 | 580.063 [569.371,606.197] | 5.676 [4.862,6.910] | 102.189 |
| `branch.yu` | 12 | 1982.570 [1825.691,2037.192] | 303.492 [278.757,313.979] | 6.533 |
| `mshot.yu` | 6 | 4068.622 [3926.010,4722.098] | 2619.441 [2592.049,2665.812] | 1.553 |
| `reenter.yu` | 7 | 3123.269 [2984.691,3372.345] | 2026.094 [1994.646,2085.285] | 1.542 |
| `search.yu` | 2 | 9895.308 [9368.784,10335.208] | 7185.119 [6912.822,7614.213] | 1.377 |
| `pending.yu` | 3 | 6530.817 [6177.231,7488.697] | 3355.482 [3168.317,4299.511] | 1.946 |
| `state.yu` | 3925 | 1.196 [1.151,1.473] | 0.492 [0.478,0.608] | 2.431 |
| `multishot.yu` | 2685 | 1.548 [1.087,2.210] | 0.628 [0.372,0.724] | 2.467 |
| `multi.yu` | 2030 | 2.745 [2.617,3.052] | 1.720 [1.576,2.388] | 1.595 |
| `protected.yu` | 2178 | 2.050 [1.842,3.274] | 1.041 [0.957,1.168] | 1.969 |
| `repeated.yu` | 2785 | 1.633 [1.313,2.619] | 1.184 [1.147,1.928] | 1.379 |
| `tour.yu` | 7 | 1798.949 [1603.090,2290.038] | 1630.096 [1220.486,1944.641] | 1.104 |
| `config.yu` | 518 | 12.510 [12.210,18.537] | 12.362 [10.699,15.689] | 1.012 |
| `string-match.yu` | 1384 | 2.773 [2.570,4.436] | 2.342 [2.031,3.384] | 1.184 |
| `error-wrap.yu` | 1228 | 4.282 [4.065,6.604] | 2.007 [1.923,3.214] | 2.133 |
| `polymorphic-depth.yu` | 1113 | 7.281 [6.256,9.922] | 4.018 [3.132,4.751] | 1.812 |
| `recursive-lists.yu` | 1406 | 7.799 [6.611,9.792] | 1.862 [1.642,2.683] | 4.189 |
| `14_orthogonal_regression.yu` | 188 | 110.558 [95.105,126.400] | 101.063 [91.373,111.141] | 1.094 |

### コンパイル込み

| 入力 | 反復数 | 従来 | 新実行器 | 倍率 |
| --- | ---: | ---: | ---: | ---: |
| `fib.yu` | 3 | 7020.515 [6914.370,7274.408] | 4152.778 [3938.431,4230.987] | 1.691 |
| `count.yu` | 13 | 1206.549 [1187.291,1280.813] | 632.208 [581.597,672.175] | 1.908 |
| `lists.yu` | 11 | 1492.848 [1349.202,1605.660] | 737.586 [667.327,877.068] | 2.024 |
| `fmap.yu` | 26 | 400.300 [331.378,437.873] | 348.002 [313.724,428.756] | 1.150 |
| `loop.yu` | 22 | 655.418 [622.501,692.439] | 60.699 [51.436,100.151] | 10.798 |
| `branch.yu` | 8 | 2314.174 [2194.103,2491.023] | 698.874 [634.832,791.333] | 3.311 |
| `mshot.yu` | 4 | 4304.522 [4183.221,4676.574] | 3149.593 [3054.272,3316.226] | 1.367 |
| `reenter.yu` | 5 | 3558.854 [3394.278,3773.641] | 2514.299 [2396.190,2745.393] | 1.415 |
| `search.yu` | 2 | 9824.332 [9519.806,10126.918] | 7802.320 [7596.338,8326.603] | 1.259 |
| `pending.yu` | 3 | 7027.787 [6699.900,7381.383] | 4000.811 [3835.863,4333.039] | 1.757 |
| `state.yu` | 35 | 271.074 [239.552,358.167] | 314.246 [292.968,345.697] | 0.863 |
| `multishot.yu` | 33 | 100.286 [94.766,174.561] | 123.969 [105.814,183.754] | 0.809 |
| `multi.yu` | 18 | 248.163 [229.279,396.981] | 347.595 [275.388,465.510] | 0.714 |
| `protected.yu` | 21 | 286.867 [225.976,420.162] | 273.756 [261.864,450.623] | 1.048 |
| `repeated.yu` | 24 | 334.365 [269.807,476.249] | 409.100 [307.961,534.614] | 0.817 |
| `tour.yu` | 4 | 3755.110 [2970.024,4181.979] | 3683.164 [2881.185,4486.578] | 1.020 |
| `config.yu` | 11 | 1694.977 [1436.084,2069.038] | 1831.548 [1666.500,2433.330] | 0.925 |
| `string-match.yu` | 12 | 890.700 [656.866,1126.584] | 872.889 [764.545,1244.615] | 1.020 |
| `error-wrap.yu` | 13 | 725.728 [561.881,936.329] | 796.909 [620.836,1105.105] | 0.911 |
| `polymorphic-depth.yu` | 24 | 221.445 [199.110,341.364] | 300.038 [250.045,524.280] | 0.738 |
| `recursive-lists.yu` | 22 | 507.955 [407.205,657.934] | 540.035 [434.790,705.834] | 0.941 |
| `14_orthogonal_regression.yu` | 10 | 1576.805 [1210.993,1740.610] | 1890.898 [1424.819,2421.469] | 0.834 |

## 正しさの照合

統合後に以下を実行した。Rust の二つの構成は重複するため合算しない。

- `syntax` で 1,582 件、`cps-experiment` で 1,919 件が成功。いずれも既定で無効の 12 件を除く。
  [CLI 回帰](../../crates/yu-core/tests/cli_cps.rs) は対象外の拒否、部分出力、後続診断、
  ファイル更新の一回性などを扱う。[実行器の回帰](../../crates/yu-core/tests/cps_runtime.rs) は 208 件。
  独立した比較ツールの 123 件も成功。
- `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が成功。
  公理の許可リストを Yulang の 145,224 宣言と SpecExamples の 41 宣言で確認した。
  [RegisterCalls](../../lean/Yulang/RegisterCalls.lean) は選択、捕捉、再開などの条件付きの性質を扱う。
  Rust の全変換と処理系間の同値性は未証明。

```bash
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked --features cps-experiment,pdf --bin yulang -p yu-core
cargo test --locked -p yu-core --features syntax --lib --bin yulang --test cps_runtime --test cli_input --test cli_cps --test script_order \
  --test script_text --test script_rows --test script_errors --test script_blocks \
  --test script_file --test script_file_at --test script_resumed_hygiene -- --test-threads=3
cargo test --locked -p yu-core --features cps-experiment --lib --bin yulang --test cli_input --test cli_cps --test cps_runtime --test script_queue \
  --test script_apply --test script_handler_state --test script_surface --test script_patterns \
  --test script_poly --test script_text --test script_arrays --test script_choice \
  --test script_rule --test script_operation_callbacks --test script_ranked_fields --test script_stored_arrows \
  --test script_blocks --test script_rows --test script_errors --test script_reference_annotations \
  -- --test-threads=3
rustfmt --edition 2024 --check tools/continuations/cps/main.rs tools/continuations/cps/engine.rs
tools/continuations/cps/run.sh test
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

### 補助的な差分検査

一時的な比較用プログラムで同一ソースを `Prelude::run_at` と
`Prelude::run_selected` に渡し、出力バイト列とエラーのデバッグ表現を照合した。
プレビュー用ホストを使い、実行前の診断も含めた。二つの集合には重複がある。

| 入力 | 総数 | 新実行器 | 従来 | 実行前に終了 | 不一致 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 回帰から抜き出した断片と実行例 | 1,957 | 871 | 50 | 1,036 | 0 |
| [原文・移植例など](../../tools/census/check_types_census.py) | 620 | 194 | 123 | 303 | 0 |

一つ目の集合では `examples/playground` の 26 件全てと番号付きの実行例 22 件のうち
19 件が新実行器を選んだ。新実行器の 871 件について深さ 0、1、2、4 の 3,484 比較でも
不一致はなかった。切り出した断片には単独では成立しないものがあり、全件を実行可能な
プログラムと数えることはできない。

統合前には [再帰と有限展開の比較](2026-12-18-resumptions/run.py) で 592 組が成功した。
生成した 1,184 入力について、深さ上限を変えて成功時の出力と上限超過を照合した
12,200 比較でも不一致はなかった。これらの補助検査は固定の回帰テストの件数に含めない。
