# 仮検査で共有した計算の検証

2026-12-31。[設計と証明の範囲](../../design/2026-12-31-probe-sharing.md)。

基準は `cacaed0840d11abc29da3043f029024bff34484c`、候補は
`6a340db2a3b25f80143c156f339fb5c83696b0dd`。
対象は型検査。構文と実行系は変更していない。
最終 release のビルド開始後に追加した Rust コードはテストだけである。

## 判断基準

受け手ごとに共有する先行辺を、同じ解の中で何本たどるかを調べる。
長さ n の鎖を短い接頭辞から順に問い合わせる。1 回ずつ独立に先行辺をたどると
1 + … + n 本、到達部分を保存すると n 本に各問い合わせの定数分が加わる。
32、128、512 の 3 段階は、4 倍にしたとき辺の読み出しが約 16 倍か 4 倍かを区別するために選んだ。
各端点で下限・積の種別・未解決の組・効果メソッドの可否を問う。
Rust の成分探索内のカウンタは順に 32、128、512 だった。
独立探索 1 種の式の値は 528、8,256、131,328。葉とその直上を直接読む定数分、
表の操作、他の段の取り直しは前者のカウンタに含まない。

既定候補に関しては元の入力列・追加列・子の列の順に最初の入力だけを残す。
二つの宛先と 64 通りの入力、複数の重複、自己辺を含む実例で順序を比較する。
整列を再利用する場合も、先行辺の復元にはポート数と入力辺数、該当行の長さに応じた
領域と走査が要る。演算の仮検査では各ポートの上下限、除算フラグと行の長さ、
演算と比較の列などを保存する。演算が失敗すれば、通常の診断経路でもう一度検査する。
仮検査の後で上限を引き継ぐ場合も上限表の保存・再設置に線形の費用がかかる。
従って作業量からだけでは採用を判断できず、後述の実時間と CPU 時間も比べた。

### 診断と差分

- 自己辺を含む 3 頂点の関係全 512 通りを 2 通りの問い合わせ順で従来の探索と比較する。
  下限が空、文字列、範囲の頂点を使う。未正規化の数値の和は鎖の始点で別に検査する。
- 独立な 2,048 本の要求を置き、開いたときには先行辺がなく、他から上限を
  受け取る点に、巡回した供給元からの同じ辺を 2 回足す。再開の初期スタックは
  その 1 点だけであり、全再計算と各点の上下限・先行列が一致する。
  未正規化の上限は引き継がない。
- 構造とスカラーの相反する要求を切り離す例では、元の辺を削ったことを検出し
  再生を見送る。最初の試験入力では、列が一つしかなく `product_demands` が
  `Unknown` で終わった。固定された要素型を持つ別の列を加えて切り離しまで到達させた。
- 除算・比較の一時的な上下限と辺が残らないこと、仮の選択に失敗しても
  通常の失敗状態になること、省略したレコードの後の引数で型が違うときに
  値の生成元と型注釈の位置を保つことも検査する。


## 作業量

[work.tsv](work.tsv) は 1 回の `Prelude::check_at(..., true)` ごとの入口回数、
ポート延べ数、未処理辺延べ数。各段を足すと重複する。
`snapshot` は `Graph::snapshot` のみであり、全ての `Clone` や複製バイト数ではない。
`body` は選択ループの中心の仮検査、`omit` は引数の省略判定、`probe` はこれらを含む
`Graph::probe` の呼び出しである。最初のテスト名と同じ行にある CASE 0 から計数する。
`open` は既定候補を保留する複製、`attempt` は入力を復元する検査に達した件数、
`leaf` は別のグラフを保存せず値の仮検査が成功した回数、
`resumed` は再整列を省けた回数、`align` と `values` は整列と値の検査である。

| 例 | snapshot 回数 | 複製ポート | 整列回数 | 整列を再利用した回数 |
| --- | ---: | ---: | ---: | ---: |
| stationarity | 4,861 → 4,641 | 474,416 → 445,654 | 7,475 → 7,224 | 341 → 592 |
| regression | 4,852 → 4,632 | 475,383 → 446,614 | 7,381 → 7,131 | 341 → 591 |
| distinct-array | 32 → 16 | 12,448 → 6,224 | 34 → 18 | 0 → 16 |
| distinct-tuple | 32 → 16 | 16,512 → 8,256 | 17 → 17 | 16 → 16 |

[sizes.tsv](sizes.tsv) は 2 例の検査を入口のポート数で 3 群に分けたものである。
128 以上のグラフに限ると、stationarity の整列は 1,242 → 1,220 回、
延べ 275,935 → 273,559 ポート。regression も 1,248 → 1,226 回、
276,983 → 274,607 ポートである。両方ともここで減らせた量は 1% 未満だった。
残る整列の延べポートの半分以上をこの群が占める。
また、stationarity の `body` でこの群に入るのは 335 回（全体の 16%）、
延べ 70,252 ポート（45%）である。回数だけでは大きい入力の費用を見落とす。
この分類は観察用で、この値を最適化の判定には使っていない。

[extension.tsv](extension.tsv) は左から例名、上限を引き継いだ回数、元の上限から
全伝播した場合の先行辺の読み出し、差分伝播での読み出しを示す。
インストール直前に両方の順序を同じ関数で再生し、全上限の一致を検査した。
組み立て直す前の仮検査と、対象外のグラフの費用は含まない。
stationarity は 215 回で 3,151 → 196、regression は 214 回で 3,141 → 195。
overlap は 1 回で両者とも 0、他の 6 例でこの引き継ぎは起きなかった。

実例では選択ループの仮検査回数は 2,083、2,076 のままである。宣言の収集をやり直す
グラフに前回の型や仮の演算選択は渡さない。未知だった点に構造が現れたり、
形の分離によって辺が削除されたりすると `UpperExtension` の前提は崩れる。
この変更で推論全体の計算量を線形とは結論できない。

### 入力と照合範囲

[従来の比較器](../2026-12-31-propagation/probe.rs) を [cases.py](cases.py) で拡張した。
実際の統計ファイル 2 本、受け手の重なる 256 個の要求、256 段の加算、
同じ引数または異なる引数からの 128 式を配列や組にまとめて 16 回開く 5 例を用いた。
さらに、重なる 256 個の文字列の長さ、並行した 32 段ずつの文字列処理、
省略の有無を交互に変える 64 呼び出し、効果ハンドラーと型に付属する実装の公開例を調べた。
再帰の 3 例は 1,024 関数の独立定義・定数の循環・引数を転送する循環で、
今回の型検査器を通らない対照である。


### 結果の一致

- 比較する 14 本の `check_at(..., true)` の出力（型の表示を含む）は両版で一致した。
  各版で `false` の場合との戻り値の第 1 成分の一致も確認した。
  再帰の 3 例はコンパイル結果に対する従来の検査を通った。
- `examples/[0-9]*.yu` 23 本と `examples/stats/*.yu` 72 本は両版で全て成功した。
  別に、型の矛盾 2 例、範囲を含む組の `Unsupported(ColonApplicationTail)` (51..74)、
  構造体を含む組の表示での `Unsupported(FieldTail)` (61..74) も両版で同じ診断だった。
  後二者の制限は残る。計 99 件の出力をバイト単位で照合した。
- 7 種の実引数、4 種の既定値、8 種の使用位置の直積 224 本は、成功 63、
  `InconsistentTypes` 147、`Unknown("len")` 14 だった。
  これに追加の言語例 5 本と比較器の固定の診断 3 本を含めた 232 件の出力も一致した。
  この集合には他の照合と共通の入力がある。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`
  は成功した。未使用の `Priced` と `letter` に対する既存の警告がある。
  下記のライブラリ 412 件（個別に検査した 36 件を含む）、`script_rows` 323 件、
  その他の結合テスト 13 スイート 249 件、計 984 件が成功した。

## 時間

[生の測定値](paired.jsonl) から各組の合計を検査回数で割り、ウォームアップを除いた
3 組の中央値と範囲を示す。単位は 1 回当たりのミリ秒。増減は中央値の比で、負が短縮。
言語例は `check_at(..., false)`、再帰の対照は `Program::compile` が対象である。

| 入力 | CPU 基準 → 候補 | 増減 | 実時間 基準 → 候補 | 増減 |
| --- | ---: | ---: | ---: | ---: |
| stationarity | 1754.127 [1282.203–1834.134] → 1870.354 [1269.978–1930.932] | +6.6% | 1847.635 [1282.305–1871.370] → 1910.282 [1270.106–2020.833] | +3.4% |
| regression | 1659.551 [1601.897–1730.413] → 1729.122 [1357.022–1759.044] | +4.2% | 1662.320 [1629.405–1822.093] → 1742.319 [1363.954–1800.061] | +4.8% |
| overlap | 14.325 [13.583–14.488] → 12.028 [11.971–12.856] | -16.0% | 14.345 [13.846–14.990] → 12.291 [11.985–12.880] | -14.3% |
| arithmetic | 5.610 [5.116–5.813] → 5.730 [5.539–5.821] | +2.1% | 5.624 [5.139–5.838] → 5.746 [5.550–5.842] | +2.2% |
| wide-array | 5.609 [5.336–7.179] → 6.233 [5.581–7.691] | +11.1% | 5.624 [5.351–7.194] → 6.351 [5.594–7.958] | +12.9% |
| wide-tuple | 6.932 [6.405–7.501] → 7.047 [6.742–7.736] | +1.7% | 6.945 [6.419–7.516] → 7.262 [6.787–7.747] | +4.6% |
| wide-mixed | 7.921 [7.268–10.762] → 8.879 [8.105–9.585] | +12.1% | 7.933 [7.282–10.778] → 8.894 [8.117–9.598] | +12.1% |
| distinct-array | 22.005 [19.826–26.827] → 22.469 [20.420–22.911] | +2.1% | 22.024 [19.838–27.019] → 22.922 [20.434–23.041] | +4.1% |
| distinct-tuple | 20.655 [20.552–24.134] → 20.553 [19.767–24.354] | -0.5% | 20.824 [20.671–24.151] → 20.567 [19.789–25.246] | -1.2% |
| strings | 16.841 [14.324–17.544] → 14.670 [12.366–14.905] | -12.9% | 17.558 [14.339–18.845] → 14.916 [12.381–17.192] | -15.0% |
| peers | 3.043 [2.921–3.161] → 3.093 [2.927–3.499] | +1.6% | 3.060 [2.959–3.174] → 3.109 [2.943–3.512] | +1.6% |
| omission | 3.181 [3.114–3.232] → 3.120 [2.794–3.202] | -1.9% | 3.209 [3.131–3.254] → 3.152 [2.804–3.464] | -1.8% |
| handler | 1.986 [1.937–2.288] → 1.857 [1.819–2.041] | -6.5% | 2.002 [1.952–2.362] → 1.870 [1.835–2.053] | -6.6% |
| attached | 1.161 [1.036–1.321] → 1.178 [1.145–1.424] | +1.4% | 1.177 [1.044–1.329] → 1.185 [1.157–1.430] | +0.7% |
| independent | 0.385 [0.369–0.397] → 0.412 [0.370–0.422] | +7.0% | 0.389 [0.380–0.399] → 0.415 [0.374–0.427] | +6.7% |
| constant-cycle | 1.976 [1.861–2.048] → 1.959 [1.744–1.971] | -0.9% | 2.006 [1.896–2.058] → 1.964 [1.757–1.978] | -2.1% |
| forward-cycle | 1.756 [1.680–2.091] → 1.778 [1.579–2.021] | +1.2% | 1.761 [1.686–2.106] → 1.783 [1.586–2.156] | +1.2% |

最初の 3 組では、overlap と strings は全組で候補の CPU 時間が短かった。
wide-array と wide-mixed は候補の中央値が 10% を超えて長かった。
とくに wide-mixed ではどちらが速いかが組によって逆転した。統計の実例でも
両版の測定範囲が大きく重なった。

### 追加の照合

同じ大きさの統計 2 例と、同じ引数の配列・組・混合の 3 例について、
[追加の 2 組](additional.jsonl) を採った。実行順の偏りを減らすため、追加分は両版を
同じ標準入出力の手順で呼んだ。以下は両方のウォームアップを除く計 5 組の集計である。
初回の 2 プロセスで 60.686 秒、追加の 2 プロセスと Python の比較器で 22.666 秒、
合わせて 83.352 秒を使った。

| 入力 | CPU 基準 → 候補 | 増減 | 実時間 基準 → 候補 | 増減 |
| --- | ---: | ---: | ---: | ---: |
| stationarity | 1655.283 [1282.203–1834.134] → 1676.197 [1269.978–1930.932] | +1.3% | 1679.885 [1282.305–1871.370] → 1711.983 [1270.106–2020.833] | +1.9% |
| regression | 1648.038 [1601.897–1730.413] → 1689.499 [1357.022–1759.044] | +2.5% | 1662.320 [1629.405–1822.093] → 1742.319 [1363.954–1800.061] | +4.8% |
| wide-array | 5.784 [5.336–7.179] → 6.233 [5.581–7.691] | +7.8% | 5.812 [5.351–7.194] → 6.351 [5.594–7.958] | +9.3% |
| wide-tuple | 7.161 [6.405–7.501] → 7.451 [6.742–7.802] | +4.0% | 7.474 [6.419–7.980] → 7.503 [6.787–8.283] | +0.4% |
| wide-mixed | 8.252 [7.268–10.762] → 8.879 [8.105–9.585] | +7.6% | 9.217 [7.282–10.778] → 9.265 [8.117–9.598] | +0.5% |

wide-array では 5 組全てで候補が遅く、組ごとの CPU 時間の差は +1.8% から +11.1%、
wide-tuple も 5 組全てで +1.7% から +8.9% だった。小幅な悪化の兆候がある。
この 2 例では受け手選択の仮検査は発生しない。wide-tuple は計数した各段の作業量も同じ。
wide-array は呼び出し先で扱うのが 6 ポートずつで、整列を 16 回省いても
節約するのは延べ 96 ポート分である。これらの時間差を特定の段に帰属させる根拠はない。
wide-mixed は組ごとの符号が揃わなかった。

受け手の重なる 2 例では先行辺を共有する変更と整合する短縮が見られた。
統計 2 例では複製と整列の作業量は減ったが、型検査時間の改善は確認できなかった。
実装は条件を絞った状態で研究用のブランチに残す。全体への速度上の利点は未確定である。
次に分けて調べるべきなのは、選択の一回ごとに必要な事実を抽出する費用と、
新しい要求が生まれても変わらない部分を毎回検査する費用である。
特に選択の入力自体が変化した場合には、単に前回の閉包を渡す方法は使えない。

## 再現

Linux x86-64 (WSL2)、Core i7-12700、rustc 1.100.1。両版とも `yu-core` の
`syntax`、release、計測器は mimalloc。デバッグの計数と計測用 release を分ける。
リポジトリのルートで実行する。T は専用の一時ディレクトリ、old と new はその中に
基準と候補をそれぞれチェックアウトした専用の作業ツリーとする。
成果を保存後に専用の一時領域と作業ツリーを片付ける。

```bash
set -eu
V=notes/verification/2026-12-31-probe-sharing
W=notes/verification/2026-12-31-inference-sets
R=notes/verification/2026-12-31-propagation
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export CARGO_BUILD_JOBS=5 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export RUST_MIN_STACK=33554432
python3 -B "$V/cases.py" "$T"
for rev in old new; do
    export CARGO_TARGET_DIR="$T/$rev-target"
    (cd "$T/$rev" && cargo build --locked --release -p yu-core --features syntax --lib)
    python3 -B "$T/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/$rev-worker"
    "$T/$rev-worker" --check >"$T/$rev.check"
    "$T/$rev-worker" --sources examples/[0-9]*.yu examples/stats/*.yu "$W/range.yu" >"$T/$rev.sources"
    "$T/$rev-worker" --sources "$T"/cases/*.yu >"$T/$rev.cases"
    mkdir "$T/$rev-count"
    git -C "$T/$rev" archive HEAD | tar -x -C "$T/$rev-count"
    python3 -B "$V/count.py" "$T/$rev-count"
    (cd "$T/$rev-count" && cargo test --locked -p yu-core --features syntax --lib -- \
        count_sources --test-threads=1 --nocapture) >"$T/$rev-count.log" 2>&1
done
for check in check sources cases; do cmp "$T/old.$check" "$T/new.$check"; done
python3 -B "$V/work.py" "$T/old-count.log" "$T/new-count.log" "$T/sizes.tsv" >"$T/work.tsv" 2>"$T/extension.tsv"
time timeout 260s taskset -c 2 "$T/old-worker" --pair "$T/new-worker" >"$T/paired.jsonl"
python3 -B "$R/compare.py" "$T/paired.jsonl"
time timeout 110s taskset -c 2 python3 -B "$V/additional.py" "$T/old-worker" "$T/new-worker" >"$T/additional.jsonl"
cat "$T/paired.jsonl" "$T/additional.jsonl" >"$T/all.jsonl"
python3 -B "$R/compare.py" "$T/all.jsonl"
```

計測時は同じ専用 target で基準の release を先に作り、退避した rlib を
`compare.py --link --lib` で指定した。計数時は別の一時 worktree で計数器を付け、
基準では追加の構造情報も出力した。集計に使う列は `count.py` と同じである。
時間の比較は計数器を含まない 2 プロセスで行う。サンプル 0 はウォームアップ。
その後 3 組の各組で、統計の 2 本は各 1 回、他の言語例は 16 回、再帰の対照は
512 回。短い例は 8 分割して先に走らせる版を交互に変える。
統計の例は標準コンテキストの直前の利用順を固定する。
実時間には他のビルドの負荷も入る。

### 回帰と監査

```bash
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
export RUST_MIN_STACK=16777216
cargo test --locked -p yu-core --features syntax --lib -- \
    'rows::graph::' 'script::attached::' 'recursive::branch::' 'recursive::graph::' \
    'rows::frontier::' 'rows::output_inputs::' 'rows::incremental::order::' \
    'rows::source::handler::' --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_rows -- \
    'annotations::' 'arithmetic::' 'attached::' 'companions::' 'defaults::' 'fields::' \
    'index::' 'list_equality::' 'list_ports::' 'lists::' 'method_arguments::' \
    'method_bodies::' 'product_defaults::' 'recursive_methods::' 'stored_arrows::' \
    'stored_lists::' --test-threads=2
cargo test --locked -p yu-core --features syntax --test attached_impl --test role_demand \
    --test script_float_rows --test script_methods --test script_errors --test script_weak \
    --test script_nested_columns --test script_aliases --test union_roles --test union_numbers \
    --test union_program --test union_capture --test recursive -- --test-threads=2
```

Lean は追加した 4 モジュールとその依存に絞った。既存の `Audit.lean` の許可リスト検査と
追加した 26 個の `#print axioms` を `--trust=0` で実行した。
対象の Yulang 宣言 18,902 個が許可リストを通過した。
リポジトリ全体の Lean ビルド・監査、Rust 全テスト、Wasm の検証は対象外。

```bash
cd lean
lake build --wfail Yulang.BatchReplay Yulang.ValueCheckpoint Yulang.ReceiverCone Yulang.UpperExtension
{
    echo 'import Yulang.BatchReplay'
    echo 'import Yulang.ValueCheckpoint'
    echo 'import Yulang.ReceiverCone'
    echo 'import Yulang.UpperExtension'
    echo 'import Lean'
    sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{p; /Axiom allowlist passed for .* from Yulang modules/q;}' Audit.lean
    sed -n '/^#print axioms Yulang.ShapeQueue.memFold$/,/^#print axioms Yulang.UnifiedInference.SccProjection.Upper.Delta.added_senders$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```
