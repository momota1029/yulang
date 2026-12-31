# 通常の型検査で共有できる制約の範囲

2026-12-31。対象は [本体の制約を一度ずつ扱うための条件](../../design/2026-12-31-main-inference.md)
と [署名の投影](../../design/2026-12-31-projection-support.md) の Rust への適用。

比較の起点は `dab40bcf991834aab1804ec3bbd33b78cbc11f0f`。既に
[仮検査の共有](../2026-12-31-probe-sharing/README.md) を含む。今回の Rust は
`bbe7b859827981219d63236b24aed3ffad2b99f0`。その後の `65f1fd20cf` は
Lean の Rust 出力器で辺と矢印の参照先を新しい配置に合わせた。計測対象の Rust は同一。

## 何を省けるか

たとえば `a | b <: c & d` の両側が固定なら、供給元をまとめて下限を作り、
要求をまとめて上限を作れる。一般の関数では途中の回答で次に加える辺や要求が変わる。
そこでは次の二つを分けた。

* 既定値を入れる前後で、選択が読む入力列と上限の回答が変わらない場合がある。
  [Program.same と Program.single](../../../lean/Yulang/CutProgram.lean) は、途中で
  次の質問を選ぶ有限の手続きでも、指定した読み書きの範囲を守るなら、追加後の
  一度の受理で足りることを示す。入力列の順序や上限の観測を落とした反例も同じ
  ファイルにある。[Rust の判定](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/default_shapes/observers.rs)
  は構造と幅が共通という条件も使う。確定できない場合や結合した検査の失敗時は元の順序で検査する。
* 要素の走査では、先に処理した範囲が後続の入力に int を供給する。
  [ElementsWave](../../../lean/Yulang/ElementsWave.lean) で、固定した一巡の間の
  情報を初期値と「到達可能な注釈済みの出力に int を供給したか」の一ビットに分けた。
  [ElementSupport](../../../lean/Yulang/ElementSupport.lean) は変化しない供給も除く。
  [Rust の選択](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/lists/elements.rs)
  で同じ先行辺を要求ごとにたどる O(k(n+m)) の上限を、一巡につき期待 O(n+m+k) に
  できる。n は点数、m は入力辺数、k は要求数。構造下限も値の下限も空なら O(n+k)。
  構造検査、レコード供給元の照会、型の負位置の探索、一巡の回数は別途かかる。

いずれも標準の推論経路で働く。利用者による切替、入力の名前や大きさによる選別はない。
Lean の主張は各モデルの仮定の下での同値性である。Rust の観測の列挙、グラフの抽出、
各ライブラリの選択、診断や実行まで含むソース全体との対応は未証明である。

## 実際に減った処理

[旧](work-control.csv)・[新](work-result.csv) は専用のコピーに [work.py](work.py)
で計数だけを加えた通常ビルド（debug、`cfg(test)` なし）。各入力を一度ずつ検査した。
統計・生物統計 3 本、ストリームと可変引数の 2 本、効果ハンドラ 1 本、
短いスクリプト 4 本、生成入力 13 本の計 23 本。各列は全入力の合計。

| 場所 | 旧回数 | 新回数 | 旧対象量 | 新対象量 |
|---|---:|---:|---:|---:|
| bodies | 10,122 | 10,122 | 391,594 | 391,594 |
| decisions | 5,415 | 3,324 | 452,333 | 238,340 |
| snapshots | 11,195 | 10,228 | 1,124,956 | 949,187 |
| solves | 15,262 | 13,176 | 889,986 | 676,411 |
| checks | 17,700 | 14,774 | 1,313,815 | 964,716 |
| sweeps | 19,940 | 16,038 | 1,620,702 | 1,138,651 |
| headers | 39,870 | 18,653 | 3,932,337 | 674,968 |
| cycle_slots | 54,750 | 21,210 | 5,794,272 | 893,045 |
| calls | 17,301 | 17,299 | 17,301 | 17,299 |
| scalar_tries | 16,080 | 16,020 | 16,080 | 16,020 |
| expanded | 12,699 | 12,691 | 12,699 | 12,691 |
| leaf_cuts | — | 2,083 | — | 213,544 |
| combined_trials | — | 1,009 | — | 100,264 |
| combined | — | 1,009 | — | 100,264 |
| waves | — | 6,331 | — | 18,353 |
| empty | — | 133 | — | 382 |
| silent | — | 3,106 | — | 9,906 |
| pending | — | 3,092 | — | 8,065 |

`bodies` は本体から制約を構築した時点、`decisions` は辞書などの選択用の仮検査、
`snapshots` はグラフの退避、`solves` は既定値解決の入口、`checks` は上下限検査、
`sweeps` は上限伝播の開始。ここまでの対象量は各入口でのポート数の和。
`headers` は構造表を確保したときの容量、`cycle_slots` は閉路検査に渡した構造表の長さ。
`calls`、`scalar_tries`、`expanded` は適用の各経路の回数を両方の列に入れた。
`leaf_cuts` と二つの `combined` 行はポート数、最後の四行は要求数を集計した。
実際に訪れた辺の数、コピーしたバイト数、ピークメモリ、時間には換算できない。

* 本体とそのポート数の合計は不変。仮検査は 38.6% 減り、上限伝播の開始は 19.6%、
  その対象ポート数の和は 29.7% 減った。適用の展開回数は 12,699 → 12,691 とほぼ変わらない。
* 既定値の葉・幅などの条件を通った 2,083 回のうち、1,009 回で一度の検査を試み、
  全て成功した。失敗経路の率はこの成功入力の集計からは推定できない。
  `stationarity` 単独でこのうち 399 回を占める。
* 要素要求は 6,331 巡のうち、下限が空の 133 巡と、待機中かによらず全ての要求が残る
  3,106 巡で、負位置の探索を省けた。残り 3,092 巡では必要な待機情報を求める。
* `strings2` の仮検査は 128 → 1 回で、要素要求の処理は 0 巡である。この入力の効果を
  一ビットによる要素要求の処理に帰属させることはできない。各変更の時間寄与も分離していない。

## 何が一致したか

[probe.rs](probe.rs) の `--report` は [通常の生成入力](programs.py) 13 件、
[既存の選択例](../2026-12-31-probe-sharing/cases.py) 229 件、
[組合せ](differential.py) 5,740 件、[境界](frontiers.py) 1,602 件の計 7,584 件。
各入力について公開型あり・なしの `check_at`、`inspect_at` とプレビュー実行、
`compile_cps_at` と両実行を記録した。出力には診断範囲、型、警告、実行エラーも含む。
両版の 22,752 行は `cmp` で一致。比較時の SHA-256 は
`ccfcf1eb9b417e1cac65fb9253e5950c76eaf48a448051c545c983de64f360c4`。
各入力を一つの報告として数えた。重複し得るプログラムの網羅性は主張しない。

[分類](compare_reports.py) では 4,504 件が拒否、3,080 件が両方の型検査を通過。
版内で実行経路を突き合わせると、3,063 件で成功して出力が一致し、12 件で同じ中断を観測した。
4 件（`called0013`、`0021`、`0023`、`0218`）は CPS の範囲外
（`Unsupported(OperatorChain)`）。以下の `receiver0647.yu` は両版で
スクリプトが `1\n` を出力し、CPS が `Err(Invalid)` を返す。未解決である。

```yu
pub probe b xs =
    my y = (1,2)
    if b: xs[0] else: y
my data = {index: \k -> k+1,}
say: probe true data
```

別に、計測と同じ 43 ファイルを `--check` で比較した（公開型の描画なし）。
従来の [生成器](../2026-12-31-probe-sharing/cases.py) の `--sources` でも、
`examples` 140 本＋固定の拒否 3 件、生成例など 247 本＋同 3 件、
`--check` の 14 件で結果が一致した。これらの集合には重なりがある。
固定の拒否には `say: ([p], 0, p)` の `Unsupported(FieldTail)` も残る。

## 通常の型検査にかかる時間

Intel Core i7-12700、Linux 6.18.58.1 WSL2、rustc 1.100.1、`--locked --release`、
`yu-core` の `syntax` 機能、計数なし。両版同一の [probe.rs](probe.rs) を
`rustc -O` でリンクし、両プロセスとも論理 CPU 2 に固定した。
常駐する標準 Prelude に対し、毎回新しいドライバで `check_at(text, path, false)` を呼ぶ。
入口テキストの読み込みと Prelude の生成は計測外。構文解析、リンク、型検査と結果の破棄を含む。
ディスクキャッシュを無効にした。CLI の起動、公開型の表示、CPS 生成、プログラム実行の
時間や、ソルバ単独の時間を測ったものではない。

最初の 3 群の入口は順に 522、778、1,264 バイトで依存先を含めて検査した。
`stream` は 7,452、`fit` は 30,730 バイト。`examples` は番号 20 以下または 23 の 21 本
（9,911 バイト）、`scripts` は `dense/mix/poly/sum` 4 本（816 バイト）を順に検査した合計。
残りは [programs.py](programs.py) の 13 本（計 49,123 バイト）。
各 64 または 128 個の宣言を含み、`strings2` は 128 段の `trim` を 2 経路に含む。

各群ごとに予熱 1 組を除外し 3 組を測定。1 標本の周回数は先頭から 1、1、1、8、2、
4、64、残り各 24 回。最大 8 分割し、版の先行順を交互に変えた。単位は群 1 周の ms、
差は各対の `100 × (新 / 旧 − 1)` の中央値。括弧内は最小～最大。負が短縮。
中央値どうしの比とは異なり、範囲は信頼区間ではない。共有環境の 3 組だけから
あらゆるプログラムでの改善は判断できない。

### 呼出スレッドの CPU 時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 556.873 (522.014–599.675) | 435.674 (432.898–507.794) | -17.072 (-21.764–-15.322) |
| regression | 574.392 (527.720–579.710) | 447.297 (446.027–518.125) | -15.480 (-22.841–-9.796) |
| pcatools | 274.431 (241.701–300.843) | 199.556 (196.692–254.658) | -28.327 (-33.668–5.361) |
| stream | 14.120 (13.679–16.965) | 13.705 (13.084–15.430) | -4.347 (-9.047–-2.941) |
| fit | 110.597 (92.331–128.468) | 106.779 (102.548–122.948) | -4.296 (-7.278–15.648) |
| examples | 18.850 (15.942–19.501) | 16.340 (14.406–21.281) | -9.634 (-13.316–9.128) |
| scripts | 1.144 (1.087–1.381) | 1.176 (1.117–1.397) | 2.809 (1.137–2.832) |
| algebra | 3.874 (3.766–3.888) | 3.773 (3.707–4.056) | -2.621 (-4.678–7.699) |
| branches | 4.843 (4.274–5.125) | 4.620 (4.025–4.759) | -5.838 (-7.150–-4.611) |
| tuples | 3.348 (3.328–3.685) | 3.279 (3.218–3.586) | -2.678 (-3.294–-2.064) |
| records | 4.443 (3.787–4.563) | 3.907 (3.464–4.113) | -8.526 (-14.387–-7.434) |
| projections | 2.685 (2.631–3.582) | 2.557 (2.468–3.569) | -4.760 (-6.206–-0.352) |
| calls | 3.009 (2.883–4.180) | 2.904 (2.750–3.899) | -6.713 (-8.617–0.730) |
| arrows | 1.576 (1.549–1.594) | 1.496 (1.443–1.576) | -6.136 (-8.402–1.720) |
| callbacks | 2.711 (2.703–2.879) | 2.538 (2.515–2.727) | -6.382 (-6.929–-5.277) |
| callbacks2 | 1.702 (1.582–1.927) | 1.603 (1.525–1.705) | -5.805 (-11.505–-3.602) |
| choices | 1.875 (1.688–2.092) | 1.764 (1.594–1.876) | -5.932 (-10.344–-5.545) |
| maps | 1.780 (1.673–1.809) | 1.580 (1.495–1.627) | -10.622 (-12.633–-8.634) |
| processors | 2.676 (2.569–2.725) | 2.450 (2.368–2.515) | -7.710 (-11.510–-4.614) |
| strings2 | 6.463 (6.083–6.540) | 0.870 (0.813–0.886) | -86.632 (-86.691–-86.296) |

### 経過時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 557.036 (522.082–600.528) | 444.700 (435.774–509.243) | -15.201 (-21.769–-14.822) |
| regression | 574.523 (540.878–580.140) | 461.981 (446.116–518.273) | -17.520 (-20.367–-9.791) |
| pcatools | 275.365 (241.879–300.939) | 199.666 (196.938–270.000) | -28.481 (-33.652–11.626) |
| stream | 14.137 (13.722–16.980) | 13.719 (13.147–15.443) | -4.187 (-9.053–-2.951) |
| fit | 110.645 (92.392–128.488) | 108.084 (106.964–122.977) | -2.314 (-4.289–15.771) |
| examples | 18.873 (16.022–19.513) | 16.488 (14.421–21.309) | -9.991 (-12.633–9.206) |
| scripts | 1.147 (1.088–1.383) | 1.181 (1.124–1.399) | 2.945 (1.115–3.317) |
| algebra | 3.880 (3.771–3.894) | 3.777 (3.710–4.070) | -2.671 (-4.722–7.951) |
| branches | 4.848 (4.277–5.131) | 4.625 (4.608–4.763) | -4.592 (-7.173–7.721) |
| tuples | 3.351 (3.331–3.691) | 3.282 (3.221–3.591) | -2.710 (-3.323–-2.059) |
| records | 4.451 (3.793–4.584) | 3.928 (3.486–4.121) | -8.080 (-14.297–-7.424) |
| projections | 2.690 (2.637–3.586) | 2.559 (2.471–4.086) | -4.849 (-6.310–13.968) |
| calls | 3.018 (2.887–4.185) | 2.908 (2.754–3.903) | -6.729 (-8.746–0.707) |
| arrows | 1.580 (1.553–1.597) | 1.502 (1.446–1.579) | -5.960 (-8.486–1.703) |
| callbacks | 2.714 (2.711–2.886) | 2.541 (2.523–2.732) | -6.377 (-6.943–-5.330) |
| callbacks2 | 1.712 (1.586–1.936) | 1.607 (1.527–1.709) | -6.123 (-11.729–-3.720) |
| choices | 1.879 (1.692–2.096) | 1.768 (1.598–1.881) | -5.907 (-10.292–-5.541) |
| maps | 1.784 (1.677–1.813) | 1.584 (1.498–1.630) | -10.669 (-12.611–-8.619) |
| processors | 2.682 (2.572–2.741) | 2.454 (2.370–2.518) | -8.147 (-11.638–-4.568) |
| strings2 | 6.466 (6.084–6.543) | 0.889 (0.814–1.392) | -86.252 (-86.621–-78.727) |

### 読み取りと限界

対ごとの CPU 時間差の中央値は 20 群中 19 群で負。3 対とも負は 13 群で、
`pcatools`、`fit`、`examples`、`algebra`、`calls`、`arrows` では 1 対が正。
`stationarity` と `regression` は全ての対で短縮した。
3 群の大きな依存先には重なりがあり、生成した 13 群も実利用の頻度を表していない。

`scripts` は 3 対とも遅く、4 ファイル合計で +15.7～32.1 µs、対ごとの比の中央値は +2.8%。
同じ 4 本の計数では両版とも仮検査 0、既定値解決 16、上限伝播の開始 21、適用の展開 22。
新版の結合検査は 0、要素の 2 巡とも待機を調べた。構造表の容量合計は 363 → 117 だが、
構造表を作る回数は 16 → 17。重複した検査を除ける機会が少ない。
この観測だけで遅延の原因や個々のファイルの時間は特定できない。

生データは [最終](result.jsonl)、[途中 1](mid.jsonl)（`fbfc9c47ab`）、
[途中 2](shared.jsonl)（`8c0167c264`）。途中の二つは同じ起点からの比較で、
`scripts` の周回数が 4、生成群は 8。短い入力のばらつきが大きく、最後の比較で
それぞれ 64、24 に増やした。変更前後の標本を混ぜていない。
計測の予算は途中の 2 回（16.319 秒、14.705 秒）と最終（22.162 秒）各 2 プロセス、
事前のプロファイル（3.313 秒）と起動前に失敗した試行（0.133 秒）も各 1 と数え、
合計 8 プロセス、56.632 秒。ビルド、時刻を採らない計数・照合・テストは別。

## 再現

リポジトリ直下から Bash で実行する。計測は上記 1 対のみ。旧版と新版の
ソースを分け、リンク時の依存候補が一意になるよう空の出力先を使う。
`cases.py` は従来の `probe.rs` とリンク補助スクリプトも生成する。

```bash
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
V=notes/verification/2026-12-31-probe-sharing
W=notes/verification/2026-12-31-inference-sets
old=dab40bcf991834aab1804ec3bbd33b78cbc11f0f
new=bbe7b859827981219d63236b24aed3ffad2b99f0
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$V/cases.py" "$tmp"
python3 -B "$M/programs.py" "$tmp/inputs"
python3 -B "$M/differential.py" "$tmp/diffs"
python3 -B "$M/frontiers.py" "$tmp/fronts"
mkdir "$tmp/main"
cp "$M/probe.rs" "$tmp/compare.py" "$tmp/main/"
for side in old new; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  git archive "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build -j3 --locked --release --lib -p yu-core --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu \
    "$tmp"/diffs/*.yu "$tmp"/fronts/*.yu > "$tmp/$side.all"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/original-$side"
  "$tmp/original-$side" --check > "$tmp/$side.wide"
  "$tmp/original-$side" --sources examples/{[0-9]*,stats/*,bioc/*,playground/*}.yu \
    > "$tmp/$side.examples"
  "$tmp/original-$side" --sources "$tmp"/inputs/*.yu "$tmp"/cases/*.yu \
    "$W/range.yu" tools/script-time/{dense,mix,poly,sum}.yu > "$tmp/$side.cases"
done
for ext in all check wide examples cases; do
  cmp "$tmp/old.$ext" "$tmp/new.$ext"
done
python3 -B "$M/compare_reports.py" "$tmp/old.all" "$tmp/new.all"
time timeout 200s taskset -c 2 "$tmp/old" --pair "$tmp/new" > "$tmp/result.jsonl"
python3 -B "$M/summary.py" "$tmp/result.jsonl"
python3 -B "$M/summary.py" "$tmp/result.jsonl" --wall
```

計数には同じシェルで別のコピーを使う。入力の順番も保存した CSV とそろえる。

```bash
export CARGO_PROFILE_DEV_DEBUG=0
for side in old new; do
  dir="$tmp/work-$side"
  mkdir "$dir"
  git archive "${!side}" | tar -x -C "$dir"
  python3 -B "$M/work.py" prepare "$dir"
  export CARGO_TARGET_DIR="$tmp/count-$side"
  (
    cd "$dir"
    cargo build --locked -j2 --features syntax --example inference_work -p yu-core
    "$CARGO_TARGET_DIR/debug/examples/inference_work" \
      examples/{10_effect_handler,21_streaming_fit,22_variable_fit,stats/stationarity,stats/regression,bioc/pcatools}.yu \
      tools/script-time/{dense,mix,poly,sum}.yu "$tmp"/inputs/*.yu > "$tmp/$side.csv"
  )
done
python3 -B "$M/work.py" compare "$tmp/old.csv" "$tmp/new.csv"
python3 -B "$M/work.py" compare "$tmp/old.csv" "$tmp/new.csv" --case stationarity
```

## 回帰と監査

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が通過。
ライブラリの `::syntax::` は 839 件通過、17 件無効、298 件対象外。
以下の統合テスト 12 本で 1,783 件通過。ワークスペース全テスト、JIT、Wasm での時間は未確認。

```bash
export CARGO_TARGET_DIR="$tmp/tests" CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=2
YULANG_SPARSE_REPORT="$tmp/Sparse.lean" \
  cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast \
  --test script_rows --test script_lists --test script_methods --test script_order \
  --test script_casts --test script_poly --test script_arrays --test script_weak \
  --test script_shape_diagnostics --test script_apply --test script_patterns \
  --test script_handlers -- --test-threads=3
(
  cd lean
  export LEAN_NUM_THREADS=4
  lake build --wfail
  lake env lean --trust=0 Audit.lean
  lake env lean --trust=0 -DwarningAsError=true "$tmp/Sparse.lean"
  for file in $(sed -n 's/^ *lake env lean --trust=0 --run \([a-zA-Z0-9]*.lean\).*$/\1/p' ../.github/workflows/lean.yml); do
    lake env lean --trust=0 --run "$file"
  done
)
```

Lean 4.35.0。既定ビルド、許可公理の監査（Yulang 170,928 宣言、SpecExamples 41 宣言）、
[CI](../../../.github/workflows/lean.yml) の実行例 24 本、Rust の探索から生成した
37 例が通過。待機位置を調べずに終了する経路が増え、従来の入力だけでは
`check_sparse_interface` が空でない待機集合を一度も観測できなくなった。
元の条件と入力は保ち、範囲を畳み込む入力を追加した。
`RunRustExposure` の初回不一致は、前述の出力器の参照先を直して再照合した。
