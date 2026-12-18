# 位置引数の構文判定とメモリ確保

2026-12-18。基準 `b797d443ab`。
[前回の計測](../2026-12-18-repeated-annotations/README.md)で
`argument_value` は数式原稿で 18,683 回、異なる引数は 1,541 箇所だった。

## 核と判定の範囲

[適用の仕様](../../../spec/03-expressions.md) §3.3 と
[核](../../../lean/Yulang/PartialEvaluation.lean)の `run` に従い、
引数を適用するたびにその呼出箇所と環境を使う。レコード式も通常の式も評価を共有しない。
効果の許可、引数の遅延、コールバックの保護を引き続き適用ごとに処理する。

[Rowan の設計](../../design/2026-09-09-successor-rowan-cst-only-amendment-draft.md)
に沿い、構文判定は同じ木を使う。単独の子が指定された種類かどうかは、
直接の子からトークンを除くと指定した子がちょうど一つ残ることに等しい。
不一致のときは子の位置や親への参照を持つノードの生成を省ける。
一致したときは元の親から子を得て位置を保つ。型検査と評価の規則は変更しない。
この実装と核の対応は未証明。

## 引数の内訳

[構文別の計数](arguments.py)は `Prelude::inspect_at` を各入力 1 回ずつ実行し、
同じ構文ノードを `SyntaxNode` の等値性で数えた。[集計結果](arguments.txt)で
数式 100 個の原稿は次のように分かれた。

| `argument_value` に渡した式 | 延べ回数 | 異なるノード数 |
| --- | ---: | ---: |
| 合計 | 18,683 | 1,541 |
| 包まれたブロックをレコードと認識 | 1,494 | 70 |
| 先頭の子がブロック以外 | 17,189 | 1,471 |
| 通常の式のうち `protected` で関数を包んだもの | 1 | 1 |

`protected` に進んだ残り 17,188 回は値をそのまま返す。ここで値の生成や
ハンドラの保護を保存する根拠はない。レコードの形が一致しなかった場合に、
子をたどる処理と捨てられる診断を省く[試作](only-child.patch)を比較した。
兄弟の数に対する上限は従来と同じで、一致時は子を得るために先頭を再走査する。
引数専用の表を追加せず、単独の子を調べる `one` にも同じ判定を使った。

`cargo test --locked -j4 -p yu-core --features syntax,pdf --test script_apply --test script_aliases --test script_surface`
は 52 件通過。試作のパッチに含めた追加テスト
`cargo test --locked -j4 -p yu-core --features syntax,pdf --test script_apply -- record_and_expression`
も 1 件通過した。全体での改善が見られず、試作は採用しなかった。

## 実行位置とメモリ確保

標準ビルドにリンクした[計測専用プログラム](sample.rs)で、通常の例の `compile_at` と
新しい `ManuscriptSession` の初回 `compile` だけを対象にした。
予熱 1 回の後の 3 回を通して、[タイマー](sample.c)で 43 µs ごとに実行位置を標本化し、
[集計](sample.py)で主な関数を調べた。外部のシンボルが得られない位置は未分類。
標本の数は呼出回数を表さない。タイマーの割り込み、取りこぼし、インライン化や
シンボル境界の影響があるため、比較用の時間とは別に扱う。

| 入力 | 標本数 | `malloc` | `__libc_free` | 未分類の外部コード |
| --- | ---: | ---: | ---: | ---: |
| 通常の例 | 1,583 | 64 | 60 | 286 |
| 数式原稿 | 13,669 | 375 | 572 | 3,081 |

両方で確保と解放が上位に現れた。同じコンパイラのバイナリ部品を使い、計測用の実行ファイルに
システムの `libmimalloc.so.3` をリンクして、メモリ確保の実装を変える効果を切り分けた。
このリンク方法は Linux 環境での予備試験に限定する。

## 比較

Core i7-12700、WSL2 Linux x86-64、論理 CPU 6、Rust 1.100.1、release。
[前回の入力と集計方法](../2026-12-18-repeated-annotations/README.md)で予熱 1 組と
5 組を比較した。順序を交互に入れ替え、最初の 3 組で一部の入力の差が小さいか変動が
大きいため 5 組を使った。出力は組番号、版（0 が基準）、通常の例、文字列、
注釈なし、注釈付き、数式原稿の初回、編集後の順で時間は ns。バイト数と命令語数が
比較内で一致した。表は ms の中央値と最小〜最大で、基準も比較ごとに取り直した。

| 比較 | 入力 | 基準 | 試作 | 中央値の変化 |
| --- | --- | ---: | ---: | ---: |
| [子の判定](only-child.txt) | 通常 40 本 | 19.480（17.842〜25.219） | 19.858（19.372〜22.348） | +1.9% |
| 同上 | 数式 100 個 | 144.888（135.783〜160.682） | 147.326（139.714〜149.337） | +1.7% |
| 同上 | 編集後 | 1.416（1.278〜2.069） | 1.450（1.326〜1.536） | +2.4% |
| [共有ライブラリ](system-mimalloc.txt) | 通常 40 本 | 23.324（20.566〜26.802） | 17.515（15.799〜21.733） | −24.9% |
| 同上 | 数式 100 個 | 151.072（149.737〜184.823） | 124.261（114.869〜132.474） | −17.7% |
| 同上 | 編集後 | 2.027（1.294〜3.166） | 1.128（1.075〜1.168） | −44.3% |

実行位置の調査 1 起動 1.070 秒、引数の計数 1 起動 0.281 秒、共有ライブラリの比較
2 起動 2.666 秒、子の判定の比較 2 起動 2.652 秒。計 6 起動、6.669 秒（ビルドを除く）。

## ネイティブの実行ファイル

ユーザーの決定（2026-12-18）に従い、ネイティブの `yulang` と `math_pdf` に
[同じアロケータ](../../../crates/yu-core/native/allocator.rs)を設定した。
`mimalloc` 0.1.52 と `libmimalloc-sys` 0.1.49 を Cargo.lock に記録した。
同梱の mimalloc 3.3.2 をビルドする。上の試験に使ったシステムの共有ライブラリは不要。
`yu-core` ライブラリには `#[global_allocator]` を置かず、組み込み先の選択を保つ。
二つの実行ファイルが属するパッケージの `syntax` 機能で依存を有効にするため、
ライブラリだけを使う場合もネイティブで同機能をビルドする際は C コンパイラが必要。
Wasm の依存からは除いた。型推論、コード生成、VM、Lean の定義は変えていない。
メモリの確保と解放の実装がプロセス全体で変わる。割り当て回数を減らす変更はない。

[同じ設定の結果](native.txt)を以下に示す。比較方法は上と同じで、`--link --native` は
測定用の実行ファイルに二つのツールと同じモジュールを組み込む。
`--link` だけの場合は従来どおり組み込み先のアロケータを使う。

| 入力 | 基準 ms | 変更後 ms | 中央値の変化 | 短縮した組数 |
| --- | ---: | ---: | ---: | ---: |
| 通常の例 40 本（15,502 バイト） | 19.560（18.117〜21.742） | 16.690（14.767〜24.804） | −14.7% | 3/5 |
| 文字列 100 段落（2,182 バイト） | 1.564（1.314〜1.639） | 1.350（1.214〜1.569） | −13.7% | 3/5 |
| 注釈なし 1,000 呼び出し（26,720 バイト） | 12.321（11.895〜12.595） | 11.242（11.042〜12.249） | −8.8% | 4/5 |
| 注釈付き 1,000 呼び出し（26,736 バイト） | 16.294（14.710〜16.539） | 15.638（14.859〜24.522） | −4.0% | 2/5 |
| 数式原稿の初回（70,891 バイト） | 158.293（149.361〜164.743） | 131.713（119.841〜220.588） | −16.8% | 3/5 |
| 第 51 式の編集後 | 1.569（1.291〜2.473） | 1.126（1.090〜1.252） | −28.2% | 5/5 |

通常の例の合計と別行式 100 個の初回コンパイルは、どちらも中央値で目標の 10% を超えた。
ただし通常の例は先に測った版が全組で速く、数式も変更後の最長時間が基準を上回った。
実行順や負荷に伴うばらつきがあり、毎回の短縮は保証できない。編集後は全組で短縮した。
追加の 2 起動は 2.843 秒。調査と比較は合計 8 起動、9.512 秒。実行と組版の速度は対象外。

## 測定順をそろえた比較

通常の例で順序の影響が大きかったので、ユーザーの承認を得て同じ二つの release 版で
[12 組の比較](balanced.txt)を行った。予熱 1 組の後、奇数組は変更版、偶数組は基準版を
先にした。版ごとの中央値の比で判定する。上の 5 組はこの集計に含めていない。
2 起動で 5.552 秒、調査と比較の合計は 10 起動、15.064 秒（ビルドを除く）。

| 入力 | 基準 ms | 変更後 ms | 中央値の変化 | 短縮した組数 |
| --- | ---: | ---: | ---: | ---: |
| 通常の例 40 本 | 19.890（17.473〜27.898） | 17.390（14.566〜28.242） | −12.6% | 7/12 |
| 数式 100 個の初回 | 154.313（141.752〜279.262） | 118.242（108.016〜257.149） | −23.4% | 11/12 |
| 第 51 式の編集後 | 1.391（1.285〜2.090） | 1.088（1.009〜1.525） | −21.8% | 11/12 |

| 入力 | 基準を先にした 6 組（基準 → 変更後、ms） | 変更版を先にした 6 組（同左） |
| --- | ---: | ---: |
| 通常の例 40 本 | 19.441 → 19.987（+2.8%） | 21.403 → 15.427（−27.9%） |
| 数式 100 個の初回 | 150.388 → 118.242（−21.4%） | 156.816 → 118.055（−24.7%） |
| 第 51 式の編集後 | 1.336 → 1.123（−15.9%） | 1.476 → 1.079（−26.9%） |

12 組の中央値では初回の両方が 10% 以上短縮し、編集後の速度も維持できた。
通常の例は測定順で差の符号が変わった。比較は同じプロセスを使い続けて順序を交替するため、
各組の先頭は直前の組の末尾と同じプロセスである。通常の例は組の冒頭に測る。
新しいプロセスの起動を含めた速度や、異なる測定順でも一律に 10% 以上の短縮が得られるかは未確認。

## 再現手順

検証資料を含むリポジトリのルートから Linux で実行する。各ビルド先には 1 構成だけを置く。
実行位置の調査は x86-64 の glibc、共有ライブラリの予備試験は `libmimalloc.so.3` が必要。
この二つは最終比較には不要。初回コンパイルの比較では VM 実行と PDF 生成を計時しない。

```bash
set -eu
out=$(mktemp -d)
h="$PWD/notes/verification/2026-12-18-compile-phases"
nt="$PWD/notes/verification/2026-12-18-argument-value"
export PYTHONPATH="$h:$PWD/tools/census/inference_time"
git worktree add --detach "$out/before" b797d443ab
git worktree add --detach "$out/after" 48f5320fec
build_tools() {
    (cd "$out/$1" && CARGO_TARGET_DIR="$out/$2" cargo build --locked --release \
        -j5 -p yu-core --features syntax,pdf --bin yulang --example math_pdf)
}
compare_compilers() {
    time timeout -k 3 45 taskset -c 6 python3 -B "$h/compare.py" --typed "$out/base" "$out/$1"
}
build_tools before baseline
python3 -B tools/census/inference_time/compile_scripts.py --link "$out/baseline" "$out/base"
build_tools after candidate
python3 -B tools/census/inference_time/compile_scripts.py --link --native "$out/candidate" "$out/native"
compare_compilers native
time timeout -k 2 58 taskset -c 6 python3 -B "$h/compare.py" --typed --pairs 12 "$out/base" "$out/native"

# 引数の内訳と単独の子の判定
TMPDIR="$out" python3 -B "$nt/arguments.py" "$out" b797d443ab
time timeout 45 taskset -c 6 python3 -B "$h/measure_phases.py" "$out/values" --visits
git -C "$out/before" apply "$nt/only-child.patch"
build_tools before syntax
python3 -B tools/census/inference_time/compile_scripts.py --link "$out/syntax" "$out/green"
compare_compilers green
git -C "$out/before" apply --reverse "$nt/only-child.patch"

# 実行位置と共有ライブラリ
rel="$out/baseline/release"
args=(--edition=2024 -O --extern "yu_core=$(find "$rel" -name 'libyu_core-*.rlib')")
for path in "$rel"/deps "$rel"/build/*/*/out; do args+=(-L "dependency=$path"); done
cc -c -O2 "$nt/sample.c" -o "$out/count.o"
rustc "${args[@]}" -C link-arg="$out/count.o" "$nt/sample.rs" -o "$out/run"
time timeout 30 taskset -c 6 python3 -B "$nt/sample.py" "$out"
rustc "${args[@]}" -l 'dylib:+verbatim=libmimalloc.so.3' \
    tools/census/inference_time/compile_scripts.rs -o "$out/mi"
readelf -d "$out/mi" | grep NEEDED
compare_compilers mi
git worktree remove "$out/before"
git worktree remove "$out/after"
```

## 正しさと適用範囲の検査

[適用範囲の決定](../../design/2026-12-18-native-allocator.md)に従い、
二つの release ビルドの実行ファイルを[同一の入力で比較](check_outputs.py)した。
通常 40 本の `check --types-full` と `run --host mock-server --print-roots` は全件成功。
終了コード、標準出力、標準エラーがそれぞれ一致した。コンソールも無効になる `--host unsupported`
でも成功 3 件、失敗 37 件の結果が一致した。型や名前を誤った 3 例も同じ診断で拒否した。
数式 100 個の原稿のソースマップと PDF（9,564 バイト）はバイト単位で一致した。

変更後の `math_pdf` で差分実行と一括実行を照合した。18 ケースのうち成功 16 件で
PDF とソースマップが一致し、失敗 2 件で診断が一致して直前の PDF が残った。
読み込むモジュールの内容を変えた 2 件でも、一括実行と同じ PDF を得た。

`yu-core` の `syntax,pdf` でライブラリとテストを検査し、1,997 件成功、失敗 0 件、
無視 12 件。整形、依存グラフ、ワークスペースと Wasm のビルド検査も通った。
Wasm の依存に `mimalloc` は含まれなかった。`System` を明示した[組み込み例](consumer.rs)
は実行結果が `42` で、`mi_malloc_aligned` のシンボルも含まなかった。ネイティブの
`yulang` と `math_pdf` はこのシンボルを含み、`libmimalloc.so` への動的依存はなかった。
JIT、他の OS と Lean の検査は行っていない。

上記の `out`、`nt` と `PYTHONPATH` を使い、リポジトリのルートから実行する。

```bash
math=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
body=$(kpsewhich HaranoAjiMincho-Regular.otf)
rel="$out/candidate/release"
python3 -B "$nt/check_outputs.py" "$out/baseline/release" "$rel" "$math" "$body"
python3 -B tools/census/yumark_session.py "$rel/examples/math_pdf" "$math" "$body" \
    "$(kpsewhich HaranoAjiGothic-Medium.otf)"
args=(--edition=2024 -O --extern "yu_core=$(find "$rel" -name 'libyu_core-*.rlib')")
for path in "$rel"/deps "$rel"/build/*/*/out; do args+=(-L "dependency=$path"); done
rustc "${args[@]}" "$nt/consumer.rs" -o "$out/consumer"
"$out/consumer"
for bin in "$rel/yulang" "$rel/examples/math_pdf" "$out/consumer"; do
    nm "$bin" | grep -w mi_malloc_aligned || true
    readelf -d "$bin" | grep NEEDED
done
export CARGO_TARGET_DIR="$out/checks" CARGO_PROFILE_DEV_DEBUG=0
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked -j4
cargo test --locked -j4 -p yu-core --features syntax,pdf --lib --tests -- --test-threads=3
cargo tree --locked -p yu-playground --target wasm32-unknown-unknown
cargo check --locked -j3 --target wasm32-unknown-unknown -p yu-playground
```
