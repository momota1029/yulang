# 通常 CLI の実行器選択と継続の計測

2026-12-22。対象は `d820d82f7e` を基に統合し、`6724455d77` でコールバックを修正した
[レジスタ実行器](../design/2026-12-22-cps-runtime.md)。
[通常の CLI](../../tools/continuations/cps/README.md) で対応する実行器を一度だけ選ぶ。
従来の Script と比較し、再帰や継続の再開で得られる短縮と、短い入力での変換費用を切り分けた。

## 結果

- 実行単体では 22 入力全てで新実行器の中央値が小さく、うち 16 入力では測定範囲も重ならなかった。
  コンパイル込みでは中央値が小さくなったものと大きくなったものが各 11 入力あった。
  双方の最小値から最大値までの範囲が重ならない入力に絞ると、短縮 8 件、増加 2 件だった。
  変換できた入力を選んだ計測であり、対象外の判定費用や全言語の平均は測っていない。
- 多重再開の `mshot` は一度捕捉して 10,000 回再開する。実行単体で 1.44 倍、
  コンパイル込みで 1.35 倍。`reenter` は 10,000 回の要求を全てその場で再開し、
  継続の退避は 0 回。分岐する `branch` は 255 回捕捉し、510 回再開した。
- 保護のない経路は操作ごとの先頭を定数時間で参照する。保護があれば通過した設置と
  境界の数に応じて走査する。一般の捕捉と再開の費用は保存・復元する値とフレームに
  依存する。`search` では要求 30,002 回のうち 10,001 回で走査し、
  60,006 スロットを保存し 60,000 スロットを復元した。
- `fib` の 150,049 呼出しと `count` の 32,000 末尾呼出しは直接実行した。
  `loop` の 10,000 要素はまとめて処理する経路に入り、ここでの 111 倍を一般の
  継続に外挿できない。短い `error-wrap` は実行単体で 4.53 µs から 2.20 µs に短縮したが、
  コンパイル込みでは 492 µs から 605 µs に増えた。小さなスクリプトの変換費用が残る。
- コールバックの修正で、クロージャ生成時に字句上の親が持つ保護の範囲を引き継ぐ。
  復元時は既に活動中の番号を探すため、最悪では保存した番号ごとに境界列を走査する。
  また、引数の保護を外すときに、関数を含み得る戻り値の構造をたどる。
  深い入れ子を持つ任意のコールバックに対する速度は今回の計測からは分からない。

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

最終比較は 1 プロセス、9.308 秒。研究中に変換費用、割り当て、再開方式を切り分けるため
承認を得て計測枠を拡大した。途中の比較 17 回を含む時間計測は 18 プロセス、計 61.657 秒。
別に割り当ての観察 12 回と原因調査 2 回を含め、計 32 プロセス。観察を含めた総所要時間は
記録が揃っていない。下表は最終比較だけを使った。

### 実行単体

| 入力 | 反復数 | 従来 | 新実行器 | 倍率 |
| --- | ---: | ---: | ---: | ---: |
| `fib.yu` | 3 | 6689.783 [6381.569,7171.429] | 3708.582 [3656.031,5286.283] | 1.804 |
| `count.yu` | 18 | 1063.417 [1049.169,1215.897] | 529.110 [516.746,636.088] | 2.010 |
| `lists.yu` | 19 | 1065.207 [1006.353,1151.650] | 342.640 [329.949,359.743] | 3.109 |
| `fmap.yu` | 160 | 71.694 [70.566,93.301] | 14.066 [12.502,15.099] | 5.097 |
| `loop.yu` | 32 | 601.203 [588.734,680.488] | 5.397 [4.886,6.404] | 111.402 |
| `branch.yu` | 10 | 2001.518 [1866.014,2189.328] | 320.964 [304.066,336.607] | 6.236 |
| `mshot.yu` | 5 | 3880.781 [3686.341,4095.870] | 2691.812 [2626.492,2912.603] | 1.442 |
| `reenter.yu` | 6 | 3072.536 [2961.829,3173.503] | 2089.115 [2049.137,2235.940] | 1.471 |
| `search.yu` | 2 | 9895.349 [9316.600,16454.030] | 7794.100 [7621.471,8067.425] | 1.270 |
| `pending.yu` | 3 | 6773.542 [6571.904,6992.503] | 3499.114 [3401.326,3716.644] | 1.936 |
| `state.yu` | 3883 | 1.181 [1.160,1.249] | 0.495 [0.482,0.522] | 2.385 |
| `multishot.yu` | 3946 | 1.076 [1.066,1.274] | 0.403 [0.393,0.417] | 2.673 |
| `multi.yu` | 1874 | 2.567 [2.505,2.767] | 1.618 [1.589,1.701] | 1.586 |
| `protected.yu` | 2546 | 1.835 [1.737,3.134] | 1.379 [0.961,3.665] | 1.331 |
| `repeated.yu` | 2561 | 1.332 [1.309,2.150] | 1.260 [1.241,1.460] | 1.057 |
| `tour.yu` | 12 | 1585.142 [1465.037,1777.358] | 1404.569 [1338.096,1664.682] | 1.129 |
| `config.yu` | 558 | 12.751 [11.610,13.742] | 11.984 [10.850,13.628] | 1.064 |
| `string-match.yu` | 1999 | 2.672 [2.614,2.897] | 2.102 [2.052,2.318] | 1.271 |
| `error-wrap.yu` | 1139 | 4.528 [4.183,4.827] | 2.204 [2.075,2.309] | 2.055 |
| `polymorphic-depth.yu` | 1940 | 5.823 [5.714,10.749] | 3.312 [3.141,6.210] | 1.758 |
| `recursive-lists.yu` | 1965 | 6.591 [6.242,6.998] | 1.686 [1.606,1.877] | 3.908 |
| `14_orthogonal_regression.yu` | 201 | 107.052 [92.871,162.377] | 103.198 [94.371,112.041] | 1.037 |

### コンパイル込み

| 入力 | 反復数 | 従来 | 新実行器 | 倍率 |
| --- | ---: | ---: | ---: | ---: |
| `fib.yu` | 3 | 7105.776 [6826.118,8077.751] | 4656.309 [4142.694,6474.875] | 1.526 |
| `count.yu` | 13 | 1268.533 [1208.530,1284.308] | 700.662 [682.119,743.652] | 1.810 |
| `lists.yu` | 11 | 1519.658 [1449.176,1598.902] | 711.229 [691.949,843.881] | 2.137 |
| `fmap.yu` | 20 | 362.289 [355.100,413.866] | 335.583 [320.498,389.258] | 1.080 |
| `loop.yu` | 20 | 681.540 [659.146,714.743] | 64.964 [57.413,92.828] | 10.491 |
| `branch.yu` | 7 | 2623.154 [2286.295,2775.618] | 802.534 [730.345,956.706] | 3.269 |
| `mshot.yu` | 4 | 4510.849 [4237.401,4954.594] | 3340.859 [3187.660,3675.540] | 1.350 |
| `reenter.yu` | 5 | 3697.029 [3423.401,4183.640] | 2684.645 [2427.354,2966.713] | 1.377 |
| `search.yu` | 2 | 10096.655 [9989.858,10376.435] | 8485.833 [8242.394,11524.433] | 1.190 |
| `pending.yu` | 3 | 7531.278 [7339.668,7759.927] | 4192.820 [4079.737,4779.095] | 1.796 |
| `state.yu` | 33 | 242.948 [234.658,289.509] | 299.677 [287.630,330.994] | 0.811 |
| `multishot.yu` | 41 | 90.584 [84.040,105.517] | 111.774 [106.022,134.256] | 0.810 |
| `multi.yu` | 33 | 252.205 [232.609,473.934] | 269.353 [259.864,297.049] | 0.936 |
| `protected.yu` | 33 | 219.973 [208.465,352.467] | 307.199 [253.681,380.141] | 0.716 |
| `repeated.yu` | 29 | 267.824 [232.268,368.372] | 326.652 [269.821,530.568] | 0.820 |
| `tour.yu` | 6 | 3088.191 [2747.666,3795.228] | 2929.564 [2741.303,3421.040] | 1.054 |
| `config.yu` | 10 | 1344.924 [1285.747,1474.580] | 1604.200 [1470.015,2410.975] | 0.838 |
| `string-match.yu` | 18 | 673.989 [647.449,739.341] | 744.528 [691.575,791.042] | 0.905 |
| `error-wrap.yu` | 19 | 491.654 [464.138,524.852] | 605.445 [559.350,636.902] | 0.812 |
| `polymorphic-depth.yu` | 30 | 225.450 [202.321,353.944] | 269.475 [251.382,328.890] | 0.837 |
| `recursive-lists.yu` | 21 | 422.566 [380.191,788.049] | 451.523 [436.490,528.310] | 0.936 |
| `14_orthogonal_regression.yu` | 12 | 1227.660 [1050.545,1358.711] | 1375.152 [1195.878,1451.996] | 0.893 |

## 正しさの照合

コールバックの修正後に以下を実行した。Rust の二つの構成は重複するため合算しない。

- `syntax` で 1,587 件、`cps-experiment` で 1,924 件が成功。いずれも既定で無効の 12 件を除く。
  [CLI 回帰](../../crates/yu-core/tests/cli_cps.rs) は対象外の拒否、部分出力、後続診断、
  ファイル更新の一回性などを扱う。[実行器の回帰](../../crates/yu-core/tests/cps_runtime.rs) は 212 件。
  独立した比較ツールの 123 件も成功。
- release でも呼び返しの回帰 4 件、文字列出力と深さ 4、5 の再帰を通常実行と
  `--experimental-cps` で確認した。深さ 4 で上限を越えたとき、通常実行は先行する
  `abc` を一度出力し、実験用の明示指定は成功時まで出力を保留する。
  `--print-roots` とスクリプト引数の組合せも確認した。
- `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が成功。
  公理の許可リストを Yulang の 145,234 宣言と SpecExamples の 41 宣言で確認した。
  [RegisterCalls](../../lean/Yulang/RegisterCalls.lean) は選択、捕捉、再開、保護の復元などの条件付きの性質を扱う。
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

### CI で見つかったコールバックの差

初回の統合 `0fdc8a74a1` では
[Callback correspondence](https://github.com/momota1029/yulang/actions/runs/50894790543) で、
例えば `chain_na.yu` の `check4` が同じ型で期待値 `108` に対して `708` を返した。
引数を経て呼び返すときに、呼び先が設置したハンドラまで保護の対象に入れていた。
また、戻り値と部分適用で引数の保護を残す範囲に違いがあった。
`6724455d77` で[保護の向きと所属](../design/2026-12-22-cps-runtime.md)を修正し、
[回帰テスト](../../crates/yu-core/tests/cps_runtime/callbacks.rs)を追加した。
以前の検査の期待値は変更していない。

修正後の通常ビルドでは次の結果を得た。生成したケースについて手元では CLI との照合を行った。
Lean による再生は [CI](../../.github/workflows/visibility.yml) で行う。

| 検査 | 観測 |
| --- | --- |
| [保護の向き](2026-12-17-signed-callbacks.py) | 599 件で値と効果行の上限が合格。上限が実測より広いものは 228 件 |
| [条件ごとの行](2026-12-17-conditional-rows.py) | 144 ファイル、2,812 呼出しで CLI エラー、型の差、値の差はいずれも 0 件 |
| [関数を運ぶ値](2026-12-17-callback-carriers.py) | 130 件中失敗 0 件 |
| [多段の呼び返し](2026-12-17-deep-callbacks.py) | 534 件中失敗 0 件 |
| [再帰と有限展開](2026-12-18-resumptions/run.py) | 592 組中失敗 0 組 |

```bash
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-target}"
cargo build --locked -p yu-core --features syntax --bin yulang
cli="$CARGO_TARGET_DIR/debug/yulang"
for group in signed-callbacks conditional-rows callback-carriers deep-callbacks; do
  python3 -u -B "notes/verification/2026-12-17-$group.py" "$cli"
done
python3 -u -B notes/verification/2026-12-18-resumptions/run.py "$cli" --jobs 2
```

### 補助的な差分検査

一時的な比較用プログラムで同一ソースを `Prelude::run_at` と
`Prelude::run_selected` に渡し、出力バイト列とエラーのデバッグ表現を照合した。
プレビュー用ホストを使い、実行前の診断も含めた。入力集合の間には重複がある。

| 入力 | 総数 | 新実行器 | 従来 | 実行前に終了 | 不一致 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 回帰から抜き出した断片と実行例 | 1,957 | 871 | 50 | 1,036 | 0 |
| [原文・移植例など](../../tools/census/check_types_census.py) | 620 | 194 | 123 | 303 | 0 |
| 4 系統のコールバックから生成した入力 | 1,407 | 1,407 | 0 | 0 | 0 |
| 再帰と有限展開の各入力 | 1,184 | 1,184 | 0 | 0 | 0 |

一つ目の集合では `examples/playground` の 26 件全てと番号付きの実行例 22 件のうち
19 件が新実行器を選んだ。新実行器の 871 件について深さ 0、1、2、4 の 3,484 比較でも
不一致はなかった。切り出した断片には単独では成立しないものがあり、全件を実行可能な
プログラムと数えることはできない。

統合前には再帰と有限展開の 1,184 入力で深さ上限を変え、成功時の出力と上限超過を照合した。
このときの 12,200 比較でも不一致はなかった。表の修正後の結果にはこの計測を含めていない。
補助検査は固定の回帰テストの件数に含めない。
