# Yumark 原稿のコンパイルと効果行の探索（2026-12-27）

旧版 `80f186fff7` と変更後 `c43d4bc8e3` を比較した。
コンパイル本体の命令数は[花とグラフ](../../../examples/yumark_graphics/main.yu)で 7.7%、
[格子路](../../../examples/yumark_paths/main.yu)で 6.7% 減った。
PDF 作成の実時間の中央値は格子路で 2 回とも短縮し、花とグラフでは増減が逆転した。
同じプロセスでの再コンパイルを含め、一貫して速くなったとは判断できない。

## 計算を省ける条件

[型推論費用の設計メモ](../../design/2026-12-22-inference-cost.md)に従い、未使用の宣言も従来どおり検査する。
[操作の捕捉と再開](../../../spec/05-effects.md)の規則と
[原稿からの要求](../../../spec/yumark.md)の扱いに変更はない。

- [継続の解析](../../../crates/yu-core/src/effect/nominal/syntax/script/effects/graph/suspension.rs)では、
  ハンドラの本体に入ってから最初の捕捉点までに到達する命令の集合を先に決める。
  捕捉点はこの集合に含め、その先に進む辺は保留する。
  次に保留した辺から探索し、既に最初の集合に入った位置では止まる。
  捕捉点を避ける別の道がある命令を、再開が必要な命令に変えてはいけない。
  最初の集合から外へ出る辺はすべて捕捉点を出発するため、この二段目で全到達集合との差がちょうど得られる。
  以前は制限を付けない探索を入口からもう一度行っていた。変更後は到達可能な各頂点の出辺を一度だけ調べる。
  頂点数を V、辺数を E とすると探索時間は引き続き O(V + E)。頂点ごとの状態と二つの作業リストを使う。
  捕捉点がない場合と対象のハンドラに `wrap` 付きの再開がある場合は探索を行わない。要求の記録順、重複、保留の解除条件は変えない。
- [制御フロー](../../../crates/yu-core/src/effect/nominal/syntax/script/effects/graph.rs)と
  [効果行の伝播](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/routes.rs)では
  空の後続リストを各頂点で直接初期化する。従来の `SmallVec` の複製では空のときも反復子で要素を追加する経路が動いた。
  出辺の挿入順と多重辺を保持する。最初に訪れた行と操作の組を覚える表は集合としてだけ使い、
  表の列挙順から操作名や診断順を決めない。
- 効果行、リストの要素型を結ぶ中心、数値表現を選ぶ構文位置、効果名の宣言元を引く内部の表では
  既存の `rustc_hash` を使う。行番号、操作番号、構文ノードなどの同一性は従来と同じキーで比較する。
  [名前の表](../../../crates/yu-core/src/effect/nominal/syntax/modules/effects.rs)のうち
  原稿に書かれた文字列を直接引く外側の表はランダム化したままにした。
  新たに版やコンパイルをまたぐキャッシュは設けていない。

核で対応する [ScriptSuffix](../../../lean/Fresh/ScriptSuffix.lean) の後続関係や
[ScriptOrder](../../../lean/Fresh/ScriptOrder.lean) の操作の順序は変わらない。
Rust の探索とその対応はテストで確認した範囲に限る。今回 Lean の変更、ビルド、公理監査は行っていない。

## 実行命令数

Callgrind で各原稿の `math_pdf --timings --flow` を各版 1 回ずつ実行した。
Ir は呼び出した関数の分を含む命令数。区間に重なりがあるため各行は足せない。

| 原稿 | 区間 | 旧版 Ir | 変更後 Ir | 減少率 |
|---|---|---:|---:|---:|
| 花とグラフ | PDF 作成全体 | 1,622,144,984 | 1,519,749,671 | 6.3% |
| 花とグラフ | `Prelude::compile_body` | 1,328,279,476 | 1,225,990,243 | 7.7% |
| 花とグラフ | `Driver::solve_with` | 565,311,333 | 514,066,356 | 9.1% |
| 花とグラフ | 効果行の `align_products` | 162,245,887 | 159,542,902 | 1.7% |
| 花とグラフ | 効果行の `propagate` | 69,582,918 | 41,465,143 | 40.4% |
| 花とグラフ | 制御フローの `Graph::build` | 44,961,272 | 25,729,160 | 42.8% |
| 格子路 | PDF 作成全体 | 1,970,171,903 | 1,871,461,613 | 5.0% |
| 格子路 | `Prelude::compile_body` | 1,474,350,894 | 1,375,140,051 | 6.7% |
| 格子路 | `Driver::solve_with` | 611,532,675 | 556,148,690 | 9.1% |
| 格子路 | 効果行の `align_products` | 186,178,082 | 183,141,017 | 1.6% |
| 格子路 | 効果行の `propagate` | 77,873,536 | 45,871,191 | 41.1% |
| 格子路 | 制御フローの `Graph::build` | 46,634,995 | 26,479,506 | 43.2% |

変更後も `align_products` にはコンパイル本体の命令数の 13.0% と 13.3% が残る。
この区間の削減余地は個々の呼び出し元を調べる必要がある。

## 実時間

[全標本](measurements.jsonl)の `group` ごとに、予熱 1 組を除く 3 組の中央値（最小–最大）を示す。
増減は変更後の中央値を旧版の中央値で割った値から 1 を引いたもの。負なら短縮。
最後の列は同じ `sample` で変更後が短かった組の数。
[比較処理](../2026-12-26-yumark-render/compare.py)は予熱を旧版から始め、組ごとに順序を反転する。

### 毎回新しいプロセスで PDF を作る

[計測器](../2026-12-27-render/bench.py)で起動から PDF の書き出し、終了までを測った。
コンパイルは同じ呼び出しの中で `math_pdf` が報告した区間。

| 原稿 | 回 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---|---:|---:|---:|---:|
| 花とグラフ | 1 | コンパイル | 177.023（169.530–185.147） | 167.672（162.452–169.480） | -5.3% | 3/3 |
| 花とグラフ | 1 | 全体 | 206.483（199.254–216.343） | 198.181（192.703–201.704） | -4.0% | 3/3 |
| 花とグラフ | 2 | コンパイル | 189.518（184.149–194.437） | 195.649（187.573–223.591） | +3.2% | 1/3 |
| 花とグラフ | 2 | 全体 | 221.131（214.986–225.418） | 228.097（221.409–256.326） | +3.2% | 1/3 |
| 格子路 | 1 | コンパイル | 193.898（187.061–204.180） | 187.788（183.728–203.490） | -3.2% | 1/3 |
| 格子路 | 1 | 全体 | 243.390（234.228–254.359） | 233.789（231.857–252.328） | -3.9% | 2/3 |
| 格子路 | 2 | コンパイル | 204.448（196.722–215.332） | 190.925（187.797–234.927） | -6.6% | 2/3 |
| 格子路 | 2 | 全体 | 255.300（246.384–270.017） | 238.304（238.254–290.353） | -6.7% | 2/3 |

### 各版のプロセスを維持して繰り返す

[各版のプロセス](compile.rs)で標準環境と主原稿の `Arc<str>` を維持し、
[交互に](paired_compile.py) `compile_with_math_literals` を呼んだ。
主原稿の読み込み、標準環境の初期化、実行と出力の照合は区間外。
コンパイル中の依存先の処理は区間に含む。
この測定で `child_cpu` が 0 なのは、子プロセスが計測中に終了しないため。

| 原稿 | 回 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---|---:|---:|---:|---:|
| 花とグラフ | 1 | コンパイル | 168.180（165.078–178.168） | 175.614（157.670–177.019） | +4.4% | 2/3 |
| 花とグラフ | 2 | コンパイル | 178.221（174.400–178.957） | 171.127（167.191–182.539） | -4.0% | 2/3 |
| 格子路 | 1 | コンパイル | 191.635（189.219–629.971） | 211.131（201.817–246.949） | +10.2% | 1/3 |
| 格子路 | 2 | コンパイル | 218.702（187.086–758.337） | 227.752（216.334–276.690） | +4.1% | 2/3 |

格子路の旧版で 600 ms を超えた回があり、同じ区間の前後で `getrusage(RUSAGE_SELF)` を取る版を別に測った。
以下は実時間と CPU 時間の各中央値。各列の中央値はそれぞれ別の標本から来ることがある。

| 原稿 | 回 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---|---:|---:|---:|---:|
| 花とグラフ | cpu | 実時間 | 178.522（170.818–439.449） | 229.656（195.328–234.728） | +28.6% | 1/3 |
| 花とグラフ | cpu | ユーザー CPU | 177.764（159.111–203.716） | 194.775（173.495–214.756） | +9.6% | 0/3 |
| 花とグラフ | cpu | システム CPU | 11.649（0.708–235.676） | 19.811（0.507–56.117） | +70.1% | 2/3 |
| 格子路 | cpu | 実時間 | 226.616（206.014–232.299） | 284.341（188.278–323.762） | +25.5% | 1/3 |
| 格子路 | cpu | ユーザー CPU | 215.092（185.758–228.322） | 199.835（188.242–245.331） | -7.1% | 1/3 |
| 格子路 | cpu | システム CPU | 11.421（3.974–20.159） | 39.006（0.000–123.861） | +241.5% | 1/3 |

追加計測では両原稿とも実時間の中央値が悪化した。格子路の 600 ms 超は再現しなかった。
花とグラフの旧版では実時間 439.449 ms のうちシステム CPU 時間が 235.676 ms の回があり、
格子路の変更後でも 323.762 ms のうち 123.861 ms の回があった。
OS 側の時間にも大きな変動がある。最初の 2 回の再コンパイルにおける変動の原因は未特定。

### 未使用ページの解放を抑えた参考計測

システム CPU 時間が大きく変わったため、計測用の両プロセスだけで
`MIMALLOC_PURGE_DELAY=-1` を指定し、mimalloc が未使用のページを OS に返す処理を抑えた。
上の CPU 時間を測る版を使用した。中央値が 0 の場合、比率は示さない。

| 原稿 | 回 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---|---:|---:|---:|---:|
| 花とグラフ | retain | 実時間 | 180.590（164.974–216.723） | 176.208（167.108–234.694） | -2.4% | 1/3 |
| 花とグラフ | retain | ユーザー CPU | 176.448（164.628–176.506） | 172.278（167.074–175.443） | -2.4% | 2/3 |
| 花とグラフ | retain | システム CPU | 4.036（0.233–40.254） | 3.918（0.000–59.199） | -2.9% | 2/3 |
| 格子路 | retain | 実時間 | 210.006（194.084–324.163） | 194.965（194.334–348.420） | -7.2% | 1/3 |
| 格子路 | retain | ユーザー CPU | 207.890（194.050–209.971） | 194.892（193.808–196.111） | -6.3% | 3/3 |
| 格子路 | retain | システム CPU | 0.000（0.000–116.240） | 0.512（0.000–135.882） | — | 0/3 |

実時間の中央値は両原稿で短縮したが、短縮した組はどちらも 1 組だけだった。
格子路の変更後でシステム CPU 時間が 135.882 ms の回も残った。
この設定だけで安定するとはいえず、メモリの保持量への影響も未計測のため、製品の既定値は変更していない。

## 条件と予算

- Core i7-12700、WSL2、x86_64 Linux 6.18.58.1、Rust 1.100.1、release、mimalloc。
  Python 3.14.4、Valgrind 3.26.0。花とグラフは主原稿 3,240 バイト、1 ページ。格子路は 3,890 バイト、2 ページ。
- 計時は CPU 8、Callgrind は CPU 12 に固定。共有環境のため、各計時コマンドの前に
  `/proc/stat` の 1 秒差分で CPU 8・9 が各 15% 以下かつ全体が 5.2 コア相当未満の状態を 4 秒連続で待った。
  計測中の負荷は制御していない。
- 型推論の仕事量、反復時の実時間、PDF 作成全体の変化を切り分けるため、了承済みの拡張枠から
  今回は 65 起動、計時 600 秒を上限にした。計測器と対象を合わせて 64 起動
  （反復 8 × 3、PDF 4 × 9、Callgrind 4）、経過時間の合計 81.598 秒。
  ビルド、負荷待ち、別途行った出力照合と回帰検査は除く。

## 結果の照合

- 花とグラフは PDF 41,714 バイト、HTML 39,132 バイト、格子路は PDF 86,958 バイト、HTML 135,161 バイト。
  各ファイルが新旧で一致した。[描画の検査](../../../tools/census/yumark_graphics.py)も通った。
- [コンパイルの計測](compile.rs)では時間を記録した後、制御命令数、警告、数式用に収集した文字列、
  公開スキームの表示、原稿を `--html` 指定で実行して得た組版命令を一緒に照合した。
  この 2 原稿で警告、収集した文字列と公開スキームは空。制御命令はそれぞれ 83,322 個と 96,242 個。
  比較に使った出力はそれぞれ 62,242 バイトと 17,217 バイト。
- 別途、[リストを渡す例](../../../examples/playground/list-ports.yu)で `work` を公開し、
  `inspect_script` の型 `int -> [batch] list int` と実行結果 `[7, 1, 9, 7, 2, 9]` が一致することを確認した。
  外側の再開を裸の再開にした例の未処理の操作（259..264）、整数を文字列に替えた例の型の不一致（297..326）、
  未宣言型の例（9..16）も診断の原因と範囲が一致した。
- [探索のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/effects/graph/suspension.rs)では、
  3 頂点の有向グラフ 512 通りと捕捉点の集合 8 通りの全 4,096 組で、
  最初の捕捉点と再開時にのみ到達できる点を独立した 2 回の不動点計算と比較した。
- Rust の単体テストは最初の 7 件と範囲を広げた 187 件の重複 6 件を除いて 188 件、
  統合テストは 13 組 434 件が通った。通常無効な別の計測 13 件は除外した。
  整形、依存グラフ、ワークスペース、Wasm のプレビューのビルド検査も通った。
  全テスト、実ブラウザ、他の CPU や OS は未検証。
  [前回](../2026-12-27-render/README.md)の行間と英文ページ数の検査は今回の対象に含めていない。

## 再現手順

この記録を追加したコミットのルートで実行する。Bash、Rust、Python 3、
Valgrind と Callgrind、Linux の `taskset`、TeX Live の `kpsewhich` と以下の 3 書体が必要。CPU 番号は使用環境に合わせる。
実測では旧版のビルド先から依存ライブラリを複製し、変更した `yu-core` は別々にビルドした。
以下は空のディレクトリで両版を作る手順。

```bash
set -eu -o pipefail
r=notes/verification/2026-12-27-manuscript-compile
prev=notes/verification/2026-12-27-render
w=$(mktemp -d)
export YUMARK_FONTS="$w/fonts" YULANG_CACHE=off CARGO_BUILD_JOBS=2
mkdir "$w/fonts" "$w/cpu"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
ulimit -s 65536
for version in before after; do
  rev=80f186fff7
  if [[ $version == after ]]; then rev=c43d4bc8e3; fi
  git worktree add --detach "$w/$version" "$rev"
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" \
    cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf)
  bin="$w/target-$version/release"
  dir="$bin/build"
  dep=()
  for d in "$dir"/*/*/out; do dep+=(-L "dependency=$d"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  rustc --edition 2024 -C opt-level=3 "$r/compile.rs" "${dep[@]}" -o "$w/driver-$version"
  rustc --cfg cpu --edition 2024 -C opt-level=3 "$r/compile.rs" "${dep[@]}" -o "$w/cpu/driver-$version"
  for task in graphics paths; do
    taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$w/$task-$version.cg" \
      "$bin/examples/math_pdf" --timings --flow "examples/yumark_$task/main.yu" "$w/$task-$version.pdf"
    callgrind_annotate --inclusive=yes --auto=no "$w/$task-$version.cg" > "$w/$task-$version.txt"
    "$bin/examples/math_pdf" --html "examples/yumark_$task/main.yu" "$w/$task-$version.html"
  done
done
for task in graphics paths; do
  for ext in pdf html; do cmp "$w/$task-before.$ext" "$w/$task-after.$ext"; done
  taskset -c 8 python3 -B "$r/paired_compile.py" "$task" "$w"
done
for task in graphics paths; do
  taskset -c 8 python3 -B "$prev/bench.py" "$task" "$w"
done
```

2 回目は最後の二つのループで `paths graphics` の順に実行した。

その後、プロセスの CPU 時間を追加で測った。

```bash
for task in graphics paths; do
  taskset -c 8 python3 -B "$r/paired_compile.py" "$task" "$w/cpu"
done
for task in graphics paths; do
  MIMALLOC_PURGE_DELAY=-1 taskset -c 8 python3 -B "$r/paired_compile.py" "$task" "$w/cpu"
done
```

## 検証コマンド

```bash
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  script::effects::graph::suspension:: script::centers:: script::rows::graph::routes:: \
  script::rows::graph::representations:: script::rows::graph::families:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  script::effects:: script::rows::graph:: script::rows::source:: script::rows::library:: \
  script::rows::retry:: script::rows::shape:: script::rows::stored:: script::rows::incremental:: \
  syntax::modules:: script::document:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_choice --test script_handler_state \
  --test script_handlers --test script_list_ports --test script_list_view --test script_lists \
  --test script_modules --test script_poly --test script_suffix --test script_resumed_hygiene \
  --test script_weak --test yumark_chapters --test typeset --no-fail-fast -- --test-threads=2
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --target wasm32-unknown-unknown --locked -p yu-core --features syntax,pdf --example yumark_preview
```
