# コンパイラの構文木走査とカーソルの確保（2026-12-26）

標準の構文木を保ったまま、不要な位置情報の生成を省いた。格子路の原稿では Rowan のカーソルの
確保が 31.2%、回帰分析では 22.8% 減った。全体の確保回数は 5 入力で 3.6–11.3% 減った。
コンパイル時間は測定系列による変動が大きい。
別に行った走査実験では、木を 1 回だけ読む場合と何度も読む場合で有利なデータ構造が異なった。

## Rowan のどの操作が重いか

[前回の計測](../2026-12-26-script-compile/README.md)に続き、同じ 5 入力でコンパイル時の確保を調べた。
Rowan 0.15.17 の読み取り専用の木では、親や位置を持つ子のカーソルを開くたびに
`cursor::NodeData::new` がヒープを使う。カーソルの複製だけなら既存の参照を共有する。
子の種類を調べて捨てる場合や、同じ関数を何回も展開する場合に違いが出る。

[走査の試作](traversal.rs)で、同一の構文木から全ノードの種類、直上の親の種類、バイト範囲を先行順に取り出した。
各方式の出力列を計時前に全件照合し、索引から直下の子にたどれることも検査した。
各入力は標準の演算子を読み込んだ `parse_file` の結果で、構造回復・構文診断が空で原文も復元できることを確認した。
原稿は YuMark の変換前、ライブラリはソースを解析した木である。

- 通常のカーソルは `SyntaxNode::descendants()` と `parent()` を使う。
- 直接走査は不変の木（green tree）から子を借り、深さに比例するスタックで位置と親の種類を保つ。
- 索引は各出現に連番を付け、元の木への参照、親の番号、開始位置、部分木の直後の番号を配列に置く。
  1 要素 24 B。1 入力の 1 回または 4 回の走査につき構築と破棄を各 1 回含む。
  表の容量は配列の確保済み領域であり、元の木と一時スタックは別に必要になる。

### 走査の CPU 時間

単位は木 1 本に対する指定回数の合計 μs。値は中央値（最小–最大）。
[最初の 3 組](traversal.txt)で組版ライブラリの 1 回走査の差が小さく、統計ライブラリではばらつきが大きかった。
[再測定の 5 組](repeat.txt)を下に示す。各系列で予熱 1 組、実行順を毎回巡回させ、
1 試料をそれぞれ 10 万、50 万ノード以上になる本数にそろえた。
生データの列は入力、ノード数、配列容量 B、本数、走査回数、試料番号（0 は予熱）、実行順、方式、CPU ns、経過 ns。

| 入力 | ノード数 | 索引の容量 (KiB) | 走査回数 | 通常のカーソル | 直接走査 | 索引作成と走査 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| regression | 314 | 12 | 1 | 16.7（13.0–26.0） | 3.5（2.8–5.8） | 6.4（5.3–7.1） |
| regression | 314 | 12 | 4 | 53.2（52.5–56.3） | 11.1（10.7–14.5） | 7.2（6.2–9.1） |
| methods | 18,336 | 768 | 1 | 897.7（770.9–1354.9） | 163.5（153.5–211.9） | 393.5（387.5–531.0） |
| methods | 18,336 | 768 | 4 | 3519.5（3286.0–4005.7） | 767.3（647.8–968.9） | 894.7（777.7–1452.9） |
| yumark_paths | 208 | 6 | 1 | 9.0（8.5–10.7） | 3.2（2.5–3.7） | 4.8（4.3–5.7） |
| yumark_paths | 208 | 6 | 4 | 37.4（35.0–38.4） | 12.7（11.3–13.4） | 6.2（5.5–7.6） |
| typeset | 55,404 | 1536 | 1 | 3630.4（3476.2–4156.8） | 2029.4（1844.7–2145.3） | 3795.0（3426.9–4134.1） |
| typeset | 55,404 | 1536 | 4 | 15021.8（14322.9–15530.0） | 8286.4（7641.6–8417.3） | 6947.4（4868.9–7470.3） |

1 回の走査では全入力で直接走査の中央値が最小だった。
[組版](../../../lib/std/yumark/typeset.yu)の 4 回走査では索引を作っても通常のカーソルの約 2.16 倍の速度になった。
[統計](../../../lib/std/stats/methods.yu)の 4 回走査では直接走査と索引の順位が系列間で逆転した。
すべての木に最初から索引を付ける根拠は得られなかった。
部分木の読み飛ばし、実際の参照解決、必要なカーソルの復元、エディタの変更反映はこの試作の比較に含まない。
コンパイラには直接走査と既存の構文情報の再利用を採用した。全体を配列にする試作はこの記録内に留めた。

### 元の木への参照をどこまで減らせるか

統計の結果を受けて、ノードの種類と長さも配列へ格納し、親の番号から配列内で親の種類を読めるようにした。
字句に戻るための参照は残る。要素は 32 B になり、組版の索引の容量は 1.5 MiB から 2 MiB に増えた。
[追加比較](fields.txt)は同じ 50 万ノード以上の単位で予熱 1 組と測定 3 組。時間の単位は同じく μs。
容量列は fields の行では 32 B 版、ほかは 24 B 版の値である。

| 入力 | 走査回数 | 直接走査 | 索引 24 B | 索引 32 B |
| --- | ---: | ---: | ---: | ---: |
| regression | 1 | 2.6（2.4–2.7） | 5.2（4.3–6.9） | 5.2（4.8–8.5） |
| regression | 4 | 10.8（9.9–11.0） | 6.6（6.3–7.0） | 7.2（6.9–7.3） |
| methods | 1 | 166.9（151.3–205.3） | 500.5（481.5–820.7） | 492.0（419.3–682.4） |
| methods | 4 | 711.5（703.3–788.5） | 787.6（751.3–863.1） | 629.4（567.1–655.8） |
| yumark_paths | 1 | 3.4（2.8–3.6） | 5.1（4.9–6.1） | 5.5（4.9–7.2） |
| yumark_paths | 4 | 11.4（11.2–12.4） | 5.3（4.9–5.3） | 6.5（5.7–6.5） |
| typeset | 1 | 2168.0（1833.3–2491.3） | 4572.5（4191.9–4592.1） | 4928.3（3948.9–6542.5） |
| typeset | 4 | 9246.0（7291.6–9475.0） | 7426.5（5610.2–7797.2） | 4651.8（3956.2–4998.4） |

大きい 2 入力の 4 回走査では、親の種類や範囲を配列内だけで読める形が有利だった。
組版ではこの系列でも 1 回走査は直接走査が速い。3 組の測定範囲では小さい 2 入力に対する追加の利点は見えない。
コンパイラに索引を入れる場合は、変換後の同じ部分木を実際に何度使うかと、
字句・診断のために元の木へ戻る費用も合わせて検証する必要がある。

## コンパイラの変更

- [依存関係](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/dependencies.rs)では
  現在の経路から親と直接のパターンを調べる。中置演算子の宣言の有無は同じファイルの根から判定し、
  名前の解決とエラーには元の箇所を使う。演算子前後の空白の判定では空白と記号を含めた子の番号を使う。
- [束縛](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)では
  局所値の継続記号の検査で開いたパターンと右辺を宣言検査に渡す。
  それ以外の宣言では従来通り署名を検査した後で右辺の個数を調べる。
  引数や型注釈の形の照合では直接の子と字句を借りる。成功時に元の出現へ戻る。
- [条件式](../../../crates/yu-core/src/effect/nominal/syntax/script/control.rs)は関数展開中、
  単一の条件とその本体、任意の else を正常に読めたときだけ同じコンパイル内で位置を共有する。
  条件と値は毎回その環境で評価する。空の範囲は保存せず、再利用時に木の根が一致することを確かめる。
  保存量は対象の式の数に比例し、照合時には深さに比例する親のたどり直しがある。
  深く入れ子にした式を何度も展開する場合の総費用は未測定。

## コンパイル全体

変更前は `ed3c6d0da4`。変更後は同じ基準にこの記録の直前の 5 コミットの差分を適用した。
測定用の作業ツリーと公開先で実装差分が一致することを検査した。
Linux 6.18.58.1 WSL2 x86-64、Core i7-12700、rustc 1.100.1、Python 3.14.4。
release、MiMalloc、CPU 8 に固定、共有環境。起動済みの標準ライブラリで入力文字列を受け取ってから
コンパイル結果を破棄するまでを測る。ファイルの事前読み込み、VM 実行、PDF の組版と書き出しは除く。

| 入力 | ソースのバイト数 | 計時 1 回のコンパイル数 |
| --- | ---: | ---: |
| [格子路の論文](../../../examples/yumark_paths/main.yu) | 3,890 | 1 |
| [花とグラフ](../../../examples/yumark_graphics/main.yu) | 3,240 | 1 |
| [回帰分析](../../../examples/stats/regression.yu) | 778 | 1 |
| [行列積](../register-throughput/numeric/gram.yu) | 177 | 3 |
| [フィボナッチ](../../../tools/continuations/cps/workloads/fib.yu) | 80 | 50 |

### カーソルの生成と保持量

最初は直前の測定用バイナリ相当のビルドで確保を 97 回に 1 回抽出し、64 B の要求の呼び出し元を調べた。
以下の比較では[専用の実行ファイル](cursors.rs)を両版にリンクし直し、予熱の後に 1 回ずつ調べた。
64 B の要求を毎回調べ、glibc の backtrace の先頭 5 フレームに
`<rowan::cursor::NodeData>::new` のコード範囲に戻る呼び出しがあったものを数えた。
異なる版でインライン化・配置・サイズが変われば再確認が必要になる。
[変更前](old-cursors.txt)と[変更後](new-cursors.txt)の列は入力、全要求回数、該当回数、ピーク増分 B。

ピーク増分はグローバルアロケータを通る生存中の要求サイズの合計が、各測定の開始時から最大で何バイト増えたかを示す。
再確保は成功時に新旧を交換する。アロケータの管理領域や未使用ページなどは含まない。
格子路では 321,040 B、花とグラフでは 316,432 B 増えた。回帰分析では 1,315,056 B 減った。

| 入力 | カーソル確保の変更前 → 変更後 | 減少率 | ピーク増分の変更前 → 変更後 (B) |
|---|---:|---:|---:|
| 格子路の論文 | 510,059 → 350,772 | 31.2% | 60,908,830 → 61,229,870 |
| 花とグラフ | 500,660 → 348,112 | 30.5% | 47,126,708 → 47,443,140 |
| 回帰分析 | 1,101,159 → 850,579 | 22.8% | 50,782,922 → 49,467,866 |
| 行列積 | 71,433 → 55,117 | 22.8% | 2,033,917 → 2,034,709 |
| フィボナッチ | 375 → 332 | 11.5% | 31,605 → 31,605 |

### すべての確保と時間

[従来の計測器](../2026-12-26-script-compile/probe.rs)と[比較手順](../2026-12-26-script-compile/compare.py)
を使った。[生データ](measurements.jsonl)の sample 0 は予熱。確保は各 1 回、時間は先攻を交替して 3 組測った。
確保回数と累積要求量には再確保も含む。呼び出し元の識別と計時は別プロセスに分けた。
用途ごとに計測器の実装が異なり、総数の微小な差はそのまま残した。

| 入力 | 要求回数の変更前 → 変更後 | 減少率 | 要求量の変更前 → 変更後 (B) | 減少率 |
| --- | ---: | ---: | ---: | ---: |
| 格子路の論文 | 1,620,415 → 1,460,944 | 9.8% | 315,305,745 → 305,189,422 | 3.2% |
| 花とグラフ | 1,451,379 → 1,298,440 | 10.5% | 265,099,209 → 255,401,482 | 3.7% |
| 回帰分析 | 2,294,236 → 2,040,828 | 11.0% | 290,067,648 → 274,034,026 | 5.5% |
| 行列積 | 147,259 → 130,675 | 11.3% | 20,001,076 → 18,956,017 | 5.2% |
| フィボナッチ | 1,188 → 1,145 | 3.6% | 92,577 → 89,825 | 3.0% |

時間はコンパイル 1 回あたりの中央値（最小–最大）。短縮率は中央値の差を変更前の中央値で割った値。
CPU は呼び出しスレッドの時間、経過は実時間。

| 入力 | 時計 | 変更前 (ms) | 変更後 (ms) | 短縮率 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 格子路の論文 | CPU | 1079.651（750.068–1172.295） | 897.372（783.757–1176.224） | 16.9% | 2/3 |
| 格子路の論文 | 経過 | 1160.381（875.912–1529.771） | 1131.988（1103.482–1497.471） | 2.4% | 2/3 |
| 花とグラフ | CPU | 952.276（841.857–963.975） | 970.475（846.710–972.843） | -1.9% | 0/3 |
| 花とグラフ | 経過 | 1057.297（984.719–1108.935） | 1005.844（939.142–1049.106） | 4.9% | 3/3 |
| 回帰分析 | CPU | 1015.711（943.254–1130.052） | 1056.398（863.723–1771.472） | -4.0% | 1/3 |
| 回帰分析 | 経過 | 1292.145（1043.931–1519.905） | 1525.726（978.335–2761.035） | -18.1% | 1/3 |
| 行列積 | CPU | 58.117（57.610–59.740） | 64.169（56.258–65.597） | -10.4% | 1/3 |
| 行列積 | 経過 | 80.257（76.748–81.834） | 85.195（68.990–94.246） | -6.2% | 1/3 |
| フィボナッチ | CPU | 0.627（0.585–0.654） | 0.552（0.509–0.584） | 12.0% | 3/3 |
| フィボナッチ | 経過 | 0.797（0.779–1.149） | 0.816（0.703–0.939） | -2.4% | 1/3 |

### 再測定

時間の振れが大きかったため、[再測定](recheck.py)で全入力について予熱 1 組と測定 5 組を取った。
行列積は 8 回、フィボナッチは 500 回を 1 試料にまとめた。[生データ](recheck.jsonl)には予熱を含めた。
経路と、取得できる場合のプログラムの語数は 2 系列・両版で一致した。

| 入力 | 時計 | 変更前 (ms) | 変更後 (ms) | 短縮率 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 格子路の論文 | CPU | 1127.903（884.836–1455.116） | 1152.230（892.313–1211.938） | -2.2% | 3/5 |
| 格子路の論文 | 経過 | 1489.538（1070.062–2515.802） | 1563.362（1152.440–2252.700） | -5.0% | 3/5 |
| 花とグラフ | CPU | 981.983（922.368–1386.739） | 864.589（672.718–1077.952） | 12.0% | 4/5 |
| 花とグラフ | 経過 | 1564.630（1420.781–2384.294） | 1245.821（868.222–1737.343） | 20.4% | 5/5 |
| 回帰分析 | CPU | 1134.594（1064.564–1216.958） | 1147.155（948.322–1419.549） | -1.1% | 4/5 |
| 回帰分析 | 経過 | 1695.707（1528.577–2154.654） | 1742.555（1165.986–2711.896） | -2.8% | 2/5 |
| 行列積 | CPU | 65.333（57.587–67.952） | 60.654（58.429–64.986） | 7.2% | 4/5 |
| 行列積 | 経過 | 92.448（68.314–128.304） | 70.815（63.332–95.675） | 23.4% | 4/5 |
| フィボナッチ | CPU | 0.714（0.666–0.796） | 0.737（0.562–0.772） | -3.1% | 3/5 |
| フィボナッチ | 経過 | 1.134（0.963–1.660） | 1.171（0.632–1.565） | -3.3% | 4/5 |

格子路は 5 組のうち 3 組で CPU 時間が短く、両版の中央値では 2.2% 長くなった。
花とグラフは 4 組で短く、中央値でも 12.0% 短くなった。いずれも最初の 3 組の中央値の比較とは方向が入れ替わった。
共有環境の負荷が高く、コンパイル全体について安定した短縮率は得られなかった。

計測の上限拡大について利用者の了承を得て、カーソルの特定・保持量の計測を通常の時間測定から分離し、
構造の比較と追加測定を含め 20 プロセス・10 分以内に設定した。
探索 2、カーソルの識別 2、走査の比較 4（除外した試行を含む）、比較用の親子 5、再測定の親子 3 の
計 16 プロセス、計測区間の合計は約 208 秒。ビルド、リンク、出力検査、テストの時間を除く。

## 検査

- 変更前後の release 版で 15 入力の終了コード、標準出力、標準エラーを比較し、全件で一致した。
  2 原稿は math_pdf の `--map --flow` で PDF と位置対応をバイト比較した。
  フォントは Latin Modern Math、原ノ味明朝 Regular、原ノ味角ゴシック Medium を両版で共用した。
  3 つの数値計算、同じ関数の異なる引数での分岐、別名と型注釈、フィールドの参照、
  未使用の署名の型名、重複引数、型と引数の誤りなどは `yulang run` で比較した。
  重複した引数は 2 番目の `x` の 10..11、未使用の型名は 23..35 を指した。
- 単体テスト 8 件と結合テスト 230 件が通った。同じ位置と部分木を異なる根で共有する条件式、
  空の兄弟、演算子の隣接、引数と別名の位置を含む。
- 上記のテストは `6d366d5dc9` に統合して実施した。公開前に `13d141d151` に載せ直して実装差分を照合し、
  追加の 33 件（再確認 3 件を含む）と `cargo fmt --check`、`cargo xtask check-graph`、
  `cargo check --workspace --locked` が通った。ワークスペース検査は共有環境のメモリが逼迫して
  いったん停止し、並行数を下げて最新の統合版で完了した。
  公開先では組版ライブラリに別件の変更が入ったため、数値と PDF 比較は上記の計測版についての結果である。
  すべてのテスト、生成物の全組み合わせ、Lean の検査は実施していない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- \
    'script::bindings::' 'script::control::' 'branch::condition::' 'script::product::' \
    'reopening_keeps_the_original_parameter_sites_and_aliases' 'surface::sparse::' --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_apply --test script_bind \
    --test script_blocks --test script_errors --test script_patterns --test script_handlers \
    --test script_surface --test script_poly --no-fail-fast -- --test-threads=1
cargo test --locked -p yu-core --features syntax --test cps_runtime --test script_stats \
    --test script_modules --test script_blocks --test script_patterns --no-fail-fast -- \
    "local_named_function_signatures" "positional_pattern_type_names" "direct_named_lambda_checks_local_type" \
    "unused_local_" "captures_are_lexical" "sequence_views_and_structural_bindings" \
    "a_retained_branch_can_rebind" "depth::" "infix::" "irrefutable_aliases_share_the_whole_input" \
    "branch_bindings_do_not_overwrite" "nested_if_and_boolean_case" \
    "methods::fit_and_predict_can_be_composed_with_a_table_and_a_metric" --test-threads=1
```

## 再現方法

この記録の追加時点のルートで Bash を使う。実行時には計測時のソースと標準ライブラリを参照する。対象の 5 コミットを計測時の基準に載せる。
`probe.rs` の引数、入力順とコンパイル経路は前回と同じ。
走査の試作はライブラリの型の一致をコンパイル時に検査する。ビルド用の Rowan が混ざった最初の試行は集計から外した。

```bash
set -euo pipefail
r=notes/verification/2026-12-26-script-cursors
prev=notes/verification/2026-12-26-script-compile
record=$(git log -1 --format=%H --diff-filter=A -- "$r/measurements.jsonl")
out=$(mktemp -d)
export YULANG_CACHE=off CARGO_BUILD_JOBS=2
git worktree add --detach "$out/base" ed3c6d0da4
git worktree add --detach "$out/work" ed3c6d0da4
git diff "$record~6" "$record^" | git -C "$out/work" apply
for name in old new; do
    tree=base
    if [[ $name == new ]]; then tree=work; fi
    (cd "$out/$tree" && CARGO_TARGET_DIR="$out/$name" cargo build --locked --release \
        -p yu-core --features syntax,pdf --lib --example math_pdf --bin yulang)
    release="$out/$name/release"
    args=()
    shopt -s nullglob
    for dir in "$release/deps" "$release"/build/*/*/out; do
        args+=(-L "dependency=$dir" -L "native=$dir")
    done
    libs=("$release"/build/*/*/out/libmimalloc-*.rlib "$release"/deps/libmimalloc-*.rlib)
    test "${#libs[@]}" = 1
    args+=(--extern "yu_core=$release/libyu_core.rlib" --extern "mimalloc=${libs[0]}")
    folder="$out/probe-$name"
    mkdir "$folder"
    rustc --edition 2024 -O "$prev/probe.rs" "${args[@]}" -o "$folder/time"
    rustc --edition 2024 -O --cfg counts "$prev/probe.rs" "${args[@]}" -o "$folder/counts"
    exe="$folder/cursors"
    rustc --edition 2024 -O -C relocation-model=static "$r/cursors.rs" "${args[@]}" -o "$exe"
    addresses=$(nm -nSC "$exe" | awk '/ [tT] <rowan::cursor::NodeData>::new$/ {print $1, $2; ++n} END {if (n != 1) exit 1}')
    read -r start size <<<"$addresses"
    (cd "$out/work" && taskset -c 8 "$exe" "$start" "$size" >"$out/$name-cursors.txt") <<'INPUTS'
paper examples/yumark_paths/main.yu
paper examples/yumark_graphics/main.yu
cli examples/stats/regression.yu
cli notes/verification/register-throughput/numeric/gram.yu
cli tools/continuations/cps/workloads/fib.yu
INPUTS
    if [[ $name == old ]]; then
        for syntax in "$release"/build/*/*/out/libyu_syntax-*.rlib "$release"/deps/libyu_syntax-*.rlib; do
            for rowan in "$release"/build/*/*/out/librowan-*.rlib "$release"/deps/librowan-*.rlib; do
                if rustc --edition 2024 -O "$r/traversal.rs" "${args[@]}" \
                    --extern "yu_syntax=$syntax" --extern "rowan=$rowan" \
                    -o "$out/traversal" 2>"$out/link.log"; then break 2; fi
            done
        done
        (cd "$out/work" && taskset -c 8 "$out/traversal") >"$out/traversal.txt"
        (cd "$out/work" && taskset -c 8 "$out/traversal" --recheck) >"$out/repeat.txt"
        (cd "$out/work" && taskset -c 8 "$out/traversal" --fields) >"$out/fields.txt"
    fi
done
mkdir -p "$out/work/$r"
cp "$r/recheck.py" "$out/work/$r/"
taskset -c 8 python3 -B "$out/work/$prev/compare.py" "$out/probe-old" "$out/probe-new" >"$out/all.jsonl"
taskset -c 8 python3 -B "$out/work/$r/recheck.py" "$out/probe-old" "$out/probe-new" >"$out/recheck.jsonl"
```
