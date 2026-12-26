# 式の読み取りと分岐の型推論にかかる費用（2026-12-26）

[組版の調査](../2026-12-26-yumark-compile/README.md)に続き、標準ライブラリを含む原稿と普通のプログラムの両方で、
コンパイラが同じ情報を読み取ったり、作業領域を確保したりする箇所を調べた。

計測した 5 入力すべてでメモリ確保の回数と累計要求量が減った。
格子路では 116,021 回、花とグラフでは 101,785 回減った。同じ入力の出力を保った。
時間と最大常駐メモリには、計測系列が変わると中央値の差が反転したものがある。
起動から PDF 出力までの一律の高速化は確認できなかった。

## 同じ判定を保つ条件

- フィールド名は [式の展開](../../../crates/yu-core/src/effect/nominal/syntax/script/expression.rs)中、
  読み取り専用の構文木から借りる。メソッド選択の優先順位は維持し、診断には元の位置を渡す。
  [レコードと引数の判別](../../../crates/yu-core/src/effect/nominal/syntax/script/product.rs)では
  直下の子の種類と個数、区切りやカンマを構文木のデータから直接読む。
  値の評価や名前の解決は行わない。整数の表記も同じ空白・コメントの除外規則で読む。
- [型の構造を合わせる処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)で、
  形を結ぶ式がすべて末端同士なら、関数の型が孤立して残っていても方向付きの値の辺だけを処理できる場合がある。
  対象は積・列・名目型・展開のないグラフで、関数型の各入力と出力が自身より前の番号を指し、
  関数型そのものに上下界がなく、個別の列の種類を解決する必要もない場合に限る。
  この条件なら関数型をたどる経路は番号が単調に減り、末端同士をまとめても循環や新たな子の等式は生じない。
  既定引数で前半の解を引き継ぐときや、関数型に触れる式があるときは通常の構造検査を通す。
  値の上下界と効果の検査は残す。
- [名目型と積の合流](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/joins.rs)では
  最初の入力を覚えた配列を、合流の辺の端点から作業領域を引く索引に使い直す。
  端点を数える走査を加える代わりに、入力・出力・型の候補を入れる 3 列を端点の代表ごとに確保する。
  端点以外は空の列を共有する。重複、辺の順序、元の番号での走査順、孤立した要求は保つ。
  [固定長の積](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/joins/fixed_products.rs)で
  異なる二つの積の供給元がなければ、衝突の候補はできない。
  頂点数を V、対象の辺数を E とすると隣接列の構築は引き続き O(V + E)。
  全頂点が参加する場合の索引参照と追加走査には費用がかかる。

[仕様 §4.7b](../../../spec/04-types.md) の型の順序、[全宣言を調べる条件](../../design/2026-12-22-inference-cost.md)、
[型引数の解決順](../../design/2026-12-24-type-constructors.md)を前提とする。
核の型や実行規則の追加はない。以下は実装の比較であり、Rust と Lean の対応証明は扱わない。

## 入力と計測範囲

変更前は `3fd7c61035`。同じ版にこの記録の直前 4 コミットに相当するコンパイラの変更だけを加えた。
公開時に取り込んだ別の変更は計測から除いた。Rust 1.100.1 の release、Python 3.14.4、共有の WSL2、
Core i7-12700 の論理 CPU 8 に固定した。両版とも `YULANG_CACHE=off`。

| 入力 | ソースのバイト数 | 計時 1 回のコンパイル数 |
| --- | ---: | ---: |
| [格子路の論文](../../../examples/yumark_paths/main.yu) | 3,890 | 1 |
| [花とグラフ](../../../examples/yumark_graphics/main.yu) | 3,240 | 1 |
| [回帰分析](../../../examples/stats/regression.yu) | 778 | 1 |
| [行列積](../register-throughput/numeric/gram.yu) | 177 | 3 |
| [フィボナッチ](../../../tools/continuations/cps/workloads/fib.yu) | 80 | 50 |

[計測プログラム](probe.rs)は標準の Prelude をプロセスごとに一つ作る。
原稿は `compile_with_math_literals` を呼び、普通のプログラムは `run_selected` の実行コールバックで空の出力を返す。
入力文字列を読んだ後からコンパイル結果の破棄までを含む。VM での実行、PDF の組版、プロセスの起動は含めない。
[比較手順](compare.py)で同じ試行番号の前後を一組とし、組ごとに実行順を交互にした。
[全試行](measurements.jsonl)の数値は `count` 回分の合計で、`sample = 0` は予熱。

### 確保したメモリ

専用の実行ファイルで予熱 1 回と本測定 1 回を行った。単位はコンパイル 1 回。
Rust のグローバルアロケータで確保、ゼロ初期化確保、再確保の要求を数え、再確保は新しいサイズ全体を加算した。
累計の要求量と最大常駐メモリは異なる。

| 入力 | 要求回数の変更前 → 変更後 | 減少率 | 要求量の変更前 → 変更後 (B) | 減少率 |
| --- | ---: | ---: | ---: | ---: |
| 格子路の論文 | 1,736,309 → 1,620,288 | 6.7% | 330,479,553 → 315,305,396 | 4.6% |
| 花とグラフ | 1,553,281 → 1,451,496 | 6.6% | 278,650,925 → 265,105,229 | 4.9% |
| 回帰分析 | 2,315,372 → 2,294,328 | 0.9% | 292,083,123 → 290,069,814 | 0.7% |
| 行列積 | 148,127 → 147,259 | 0.6% | 20,173,506 → 20,001,076 | 0.9% |
| フィボナッチ | 1,209 → 1,188 | 1.7% | 94,213 → 92,577 | 1.7% |

### コンパイル時間

確保量の集計を外して予熱 1 組、本測定 3 組。各回をコンパイル 1 回当たりに直して中央値（最小–最大）を取った。
CPU は計測スレッドの CPU 時間、経過は単調時計で測った実時間。
短縮率は 1 から変更後と変更前の中央値の比を引いた値で、負は増加を示す。

| 入力 | 時計 | 変更前 (ms) | 変更後 (ms) | 短縮率 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 格子路の論文 | CPU | 1281.426（944.344–1440.454） | 1137.384（939.296–1604.957） | 11.2% | 1/3 |
| 格子路の論文 | 経過 | 2243.585（1520.401–2497.523） | 1649.624（1146.060–2357.773） | 26.5% | 2/3 |
| 花とグラフ | CPU | 933.479（823.205–956.050） | 848.971（782.686–1061.322） | 9.1% | 2/3 |
| 花とグラフ | 経過 | 1329.195（1149.983–1725.481） | 1111.324（1068.732–1272.968） | 16.4% | 2/3 |
| 回帰分析 | CPU | 1338.315（1158.142–1369.720） | 1416.882（1327.961–1647.849） | -5.9% | 1/3 |
| 回帰分析 | 経過 | 2071.295（1742.002–2220.283） | 2230.076（1801.841–2668.362） | -7.7% | 1/3 |
| 行列積 | CPU | 68.293（67.221–77.148） | 67.082（63.680–68.641） | 1.8% | 2/3 |
| 行列積 | 経過 | 152.979（82.163–189.425） | 93.723（83.699–105.390） | 38.7% | 2/3 |
| フィボナッチ | CPU | 0.752（0.668–0.829） | 0.934（0.772–1.192） | -24.3% | 0/3 |
| フィボナッチ | 経過 | 0.975（0.915–1.138） | 1.263（0.941–1.739） | -29.6% | 1/3 |

格子路と花ではコンパイルの経過時間の中央値がそれぞれ 26.5%、16.4% 下がった。
格子路の CPU 時間は短縮した組が 1 組だけで、行列積も経過時間と CPU 時間で差の大きさが異なる。
共有環境での 3 組から、経過時間の差すべてを実装に帰属できない。

### 回帰分析とフィボナッチの再検査

最初の系列では、この 2 入力で時間の中央値が延びた。特にフィボナッチは 3 組とも CPU 時間が延びた。
そこで [追加の 5 組](recheck.jsonl)では、フィボナッチは 100 回コンパイルするごとに版を交互に切り替え、
各版 10 ブロック、片方につき合計 1,000 回を一組とした。回帰分析は従来どおり各版 1 回で一組。
各組の合計時間を回数で割った。予熱は別に 1 組。表の単位はコンパイル 1 回分。

| 入力 | 時計 | 変更前 (ms) | 変更後 (ms) | 短縮率 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| フィボナッチ | CPU | 0.566（0.505–0.616） | 0.498（0.445–0.530） | 11.9% | 5/5 |
| フィボナッチ | 経過 | 0.694（0.588–0.935） | 0.552（0.504–0.705） | 20.3% | 5/5 |
| 回帰分析 | CPU | 1238.532（1058.043–1355.477） | 1181.284（918.250–1263.017） | 4.6% | 4/5 |
| 回帰分析 | 経過 | 1377.042（1257.925–1541.405） | 1373.524（1038.359–1448.400） | 0.3% | 4/5 |

フィボナッチの追加系列では全組で短縮した。回帰分析の経過時間の中央値はほぼ同じ。
最初の系列と結論が変わるため、独立に記載した。ここで測ったのは再帰を含むソースのコンパイルである。

### 格子路の PDF を起動から出力まで測る

[単発の出力](print.py)は新しいプロセスで `math_pdf --flow` を実行する。
[最初の 3 組](cold.jsonl)では経過時間が全組で延び、最大常駐メモリの中央値も増えた。
CPU は `wait4` が返したユーザー時間とシステム時間の合計。最大常駐メモリには `ru_maxrss` を使った。

| 処理 | 変更前 | 変更後 | 減少率 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| 最大常駐メモリ (MiB) | 121.06（117.98–132.20） | 130.13（127.02–131.57） | -7.5% | 1/3 |
| プロセス CPU (ms) | 1443.16（1399.32–1559.40） | 1518.53（1476.89–1603.28） | -5.2% | 1/3 |
| 経過 (ms) | 1806.10（1701.22–1956.87） | 1964.29（1707.60–1983.17） | -8.8% | 0/3 |

[追加の 5 組](stages.jsonl)は `--timings` を付けてコンパイル段階を分けた。各系列で別に 1 組を予熱した。

| 処理 | 変更前 | 変更後 | 減少率 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| コンパイル経過 (ms) | 1284.28（1110.19–1332.45） | 1280.04（1048.89–1876.46） | 0.3% | 3/5 |
| 最大常駐メモリ (MiB) | 136.17（119.14–142.27） | 128.04（117.31–133.98） | 6.0% | 4/5 |
| プロセス CPU (ms) | 1499.79（1255.32–1645.04） | 1361.53（1180.89–1722.06） | 9.2% | 2/5 |
| 経過 (ms) | 1646.34（1407.53–1834.02） | 1514.68（1283.17–2270.65） | 8.0% | 2/5 |

追加系列でコンパイルの中央値の差は 0.3% だった。全体の経過時間と最大常駐メモリは中央値の差が反転した。
プログラムが要求するメモリの削減が、初回の実時間や最大常駐メモリでも再現するかは未確定。

計測枠の拡張は依頼者の承認済み。探索用の確保元サンプリング、確保量の予備確認、
比較用の Python 4 回、コンパイル計測用 6 プロセス、PDF 出力 20 プロセスの計 32 回。
計時した 4 系列は計 131 秒（70、16、25、20 秒）。探索と予備確認を含めて約 141 秒。
ビルドと出力の照合用の実行は別。探索は前回の組版変更を含む手元の版で行い、表の値は全て上記の同一基準で採った。

## 検証の範囲

- 変更前と変更後で、原稿の制御命令数は格子路が 95,486、花とグラフが 82,355 で等しかった。
  他の 3 入力はすべてレジスタ実行器を選んだ。記録の `words` はこの場合は 0 とした。
- 両版の実行ファイルを使い、格子路と花の `math_pdf --map --flow` の PDF と位置情報、
  回帰分析・行列積・フィボナッチの `yulang run` の標準出力、標準エラーと終了状態を比較した。
  すべて一致した。フィールド不足、未知のメンバー、組の添字範囲外、戻り値の型不一致でも
  診断の位置と内容が一致した。
- 計測版で型推論グラフの単体テスト 59 件と対象の結合テスト 192 件が通った。
  公開先との統合後に整形、依存グラフ、ワークスペース全体のビルド検査を行った。

## 再現

この記録を追加した版のルートで Bash を使う。計測対象の変更を同じ基準へ載せる。
Cargo の通常の配置と、依存ライブラリが個別の build ディレクトリに入る配置に対応する。

```bash
set -euo pipefail
r=notes/verification/2026-12-26-script-compile
record=$(git log -1 --format=%H --diff-filter=A -- "$r/measurements.jsonl")
out=$(mktemp -d)
export YULANG_CACHE=off CARGO_BUILD_JOBS=2
git worktree add --detach "$out/base" 3fd7c61035
git worktree add --detach "$out/work" 3fd7c61035
git diff "$record~5" "$record^" | git -C "$out/work" apply
for name in old new; do
    tree=base
    if [[ $name == new ]]; then tree=work; fi
    (cd "$out/$tree" && CARGO_TARGET_DIR="$out/$name" cargo build --locked --release \
        -p yu-core --features syntax,pdf --lib --example math_pdf --bin yulang)
    release="$out/$name/release"
    args=()
    shopt -s nullglob
    for dir in "$release/deps" "$release"/build/*/*/out; do args+=(-L "dependency=$dir" -L "native=$dir");done
    libs=("$release"/build/*/*/out/libmimalloc-*.rlib "$release"/deps/libmimalloc-*.rlib)
    test "${#libs[@]}" = 1
    lib="$release/libyu_core.rlib"
    test -f "$lib"
    args+=(--extern "yu_core=$lib" --extern "mimalloc=${libs[0]}")
    mkdir -p "$out/probe-$name"
    rustc --edition 2024 -O "$r/probe.rs" "${args[@]}" -o "$out/probe-$name/time"
    rustc --edition 2024 -O --cfg counts "$r/probe.rs" "${args[@]}" -o "$out/probe-$name/counts"
done
timeout 245 taskset -c 8 python3 -B "$r/compare.py" "$out/probe-old" "$out/probe-new" >"$out/all.jsonl"
export YUMARK_FONTS="$out/fonts"
mkdir "$YUMARK_FONTS"
for face in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$face")" "$YUMARK_FONTS/$face"
done
oldpdf="$out/old/release/examples/math_pdf"
newpdf="$out/new/release/examples/math_pdf"
timeout 90 taskset -c 8 python3 -B "$r/print.py" "$oldpdf" "$newpdf" >"$out/cold.jsonl"
timeout 188 taskset -c 8 python3 -B "$r/compare.py" --recheck "$out/probe-old" "$out/probe-new" >"$out/recheck.jsonl"
timeout 130 taskset -c 8 python3 -B "$r/print.py" --stages "$oldpdf" "$newpdf" >"$out/stages.jsonl"
```

対象のテストは以下のとおり。全テスト、Lean の検証、Wasm での実行はこの比較の対象外。

```bash
cargo test --locked -p yu-core --features syntax --lib -- 'script::rows::graph::' --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_apply --test script_poly \
    --test script_blocks --test script_errors --test script_ranked_fields --test script_float_rows \
    --no-fail-fast -- --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_rows -- \
    'joins::' 'products::' 'structured::' 'product_defaults::' 'projection' \
    'value_and_latent_parameters_open_together' 'recursive_component_shares_ports_and_generalizes_for_the_next_user' \
    --test-threads=1
cargo test --locked -p yu-core --features syntax --test cps_runtime --test script_stats --no-fail-fast -- \
    'depth::' 'methods::fit_and_predict_can_be_composed_with_a_table_and_a_metric' --test-threads=1
```
