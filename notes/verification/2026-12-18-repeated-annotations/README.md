# 単純な型注釈と仮引数の束縛を繰り返す費用

2026-12-18。基準 `241fb4447b`。[前回の初回コンパイルの調査](../2026-12-18-compile-phases/README.md)
を受け、型注釈の分解と仮引数の準備にかかる費用を調べた。

## 共有する範囲

[型注釈の仕様](../../../spec/04-types.md) §4.2 に従い、呼び出すたびにその引数を検査し、
公開型、実行される計算、効果の順序を保つ。
[核の評価](../../../lean/Yulang/PartialEvaluation.lean) の `run` では、同じ `.lam` の本体を
呼び出す場合も、`.app` で渡した計算をその都度 `Env.cons` で環境に加える。
仮引数の綴りや注釈の構文を取り出す処理はこの核への変換前にある。
評価規則と型の関係を変更しない。Rust との対応は未証明。

- `prepare_parameter` の既存の表に、単独の識別子を単純な型で注釈した場合も登録する。
  表の寿命はコンパイルごとの Driver に限る。参照の束縛や失敗し得る名前は元の処理に任せ、
  型の不一致を含む診断順を変えない。呼び出しごとに新たに引数を保護し、その値を検査する。
- `expect` では子ノードのない型名について、型引数や修飾を必要とする構文の分解を省く。
  別名やモジュールの解決、暗黙の変換と診断位置は元の注釈と現在の呼び出しに従う。
- 値、効果、辞書、生成した命令は保存しない。型注釈や引数を見落とす場合や
  通常のコンパイルが悪化した場合は、変更を外して基準と比較する。

## どこで同じ注釈を読むか

[回数の計測](visits.py)は `Prelude::inspect_at` を 1 入力 1 回ずつ実行する。
[変更前](before.txt)と[変更後](after.txt)の列は処理名、延べ回数、異なる構文ノード数。
表は数式原稿での値。`expect_named` は最終版では共通化した `named_target` の入口を数えた。

| 処理 | 変更前（異なるノード） | 変更後（異なるノード） |
| --- | ---: | ---: |
| `prepare_parameter` を呼んだ回数 | 4,367（351） | 361（351） |
| 引数の束縛で `bind_pattern` に入った回数 | 4,207（191） | 22（12） |
| 値の束縛も含む `bind_pattern` | 12,680（374） | 8,495（195） |
| `expect` による値の検査 | 10,214（260） | 10,214（260） |
| うち子のない単独の型名 | 10,092（248） | 10,092（248） |
| `Arguments::read` による引数列の分解 | 9（9） | 9（9） |

型名の数は構文だけを見た値で、短い経路を通った回数とは限らない。
型名が単独でも、列挙子やリスト、未確定の格納形式には専用の検査を残す。
`Arguments::read` は繰り返しがなく、保存対象にしなかった。
位置引数を一つずつ処理する `argument_value` は 1,541 箇所で 18,683 回のまま。
計算引数やコールバックの扱いは適用時の情報に依存する。

既存の仮引数の表は 1 箇所に高々 1 件の情報を保つ。追加した項目は名前と注釈の構文ノードで、
表を独立に作り直す処理はない。今回の入力では表の検索に失敗して準備に進む回数が減った。
計算量は引き続き呼び出し回数に比例する。初回には名前を検査して表に入れる費用が生じる。

## コンパイル全体の時間

Core i7-12700、WSL2 Linux x86-64、Rust 1.100.1、release、論理 CPU 6。
[全体比較](../2026-12-18-compile-phases/compare.py)の `--typed` で
[従来の入力](../2026-12-18-compile-phases/README.md)に
`scale (x:int) (y:int):int` を 1,000 回呼ぶ入力を加えた。
通常の例、文字列、注釈付きの入力では `compile_at` を用いた。注釈なしの入力は
`inspect_script` なので、注釈の有無による時間差を求めるには使えない。
数式は毎回新しい `ManuscriptSession` で始め、第 51 式だけを変える 3 編集の中央値を
編集後の 1 標本とした。ファイルの読み込み、標準環境の準備、実行、組版は計時外。

基準と各版をそれぞれ 1 起動にまとめた。予熱 1 組の後、順序を交互にして
最初の 3 組で差が小さいかばらついたため、同じプロセスで 5 組まで比較した。
全入力でバイト数と `control_words()` が一致した。
[最終版の結果](comparison.txt)の各行は組番号、版（0 が基準、1 が変更後）、
次の表の順の時間（ns）。表は ms の中央値と最小〜最大。

| 入力 | 基準 | 変更後 | 中央値の変化 | 短縮した組数 |
| --- | ---: | ---: | ---: | ---: |
| 通常の例 40 本の合計（15,502 バイト） | 24.236（19.004〜29.684） | 20.712（18.622〜25.995） | −14.5% | 3/5 |
| 文字列 100 段落（2,182 バイト） | 1.546（1.497〜1.865） | 1.456（1.416〜1.501） | −5.8% | 4/5 |
| 注釈なし 1,000 呼び出し（26,720 バイト） | 12.869（11.891〜15.564） | 12.484（12.250〜13.475） | −3.0% | 3/5 |
| 注釈付き 1,000 呼び出し（26,736 バイト） | 18.138（17.059〜21.879） | 16.131（15.360〜16.560） | −11.1% | 5/5 |
| 別行式 100 個の初回（70,891 バイト） | 153.568（149.326〜195.574） | 160.019（153.571〜177.354） | +4.2% | 2/5 |
| 編集後 | 1.702（1.348〜2.907） | 1.798（1.420〜2.656） | +5.6% | 1/5 |

注釈付き入力は全組で短縮し、範囲も分かれたため、単純な仮引数と型名を扱う変更を採用した。
他の入力は範囲が重なる。数式原稿の時間短縮は確認できず、悪化の可能性も残る。
再利用に成功した編集は [`ManuscriptSession::compile`](../../../crates/yu-core/src/effect/nominal/syntax/script/document.rs)
で `compile_reporting` を呼ばない。この経路では仮引数や型注釈を再検査しない。

- [試作 1](first.patch)はレコードの別名がある場合に従来経路に戻した。
  [比較](trial1.txt)で注釈付き入力 −12.0%、数式初回 −2.8%、編集後 +26.8%。
- [試作 2](second.patch)は別名の検査を残し、構造体のフィールドで型引数のない注釈を
  開いたリストとして分解する処理も省いた。[比較](trial2.txt)で注釈付き入力 −8.6%、
  数式初回 +3.5%、編集後 +11.0%。別名の検査と型名の解決で定義元を二度調べていたため、
  最終版で同じ表を渡すようにした。試作と最終版の標本は合算していない。

## 再現手順

計測用の起動は回数の調査 2 回、全体比較 3 回 × 2 版で計 8 回。
実時間は回数の調査が変更前 0.274 秒、変更後 0.375 秒、全体比較が
試作 1、試作 2、最終版の順に 2.920、3.265、2.907 秒。合計 9.741 秒でビルドは除く。
計時した 3 回の比較中に別の検査やビルドは起動していない。

`241fb4447b` はタプル参照の修正を含む。未公開の計測記録があるローカルの
`24ebea3769` と先端が分かれていたため、両方に同じ変更を適用し
`git patch-id --stable` の一致を確認した。以下は計時した版を組み立てる手順。
リポジトリのルートで実行し、依存パッケージは取得済みとする。

```bash
set -eu
out=$(mktemp -d)
h="$PWD/notes/verification/2026-12-18-compile-phases"
nt="$PWD/notes/verification/2026-12-18-repeated-annotations"
export CARGO_TARGET_DIR="$out/target" PYTHONPATH="$PWD/tools/census/inference_time"
base=241fb4447b
change=$(git log -1 --format=%H --fixed-strings --grep='Reuse simple annotated parameter plans and skip compound checks for bare types')
git worktree add --detach "$out/src" "$base"
build_compiler() {
    (cd "$out/src" && cargo build --locked --release -j5 -p yu-core --features syntax,pdf --example math_pdf)
    python3 -B tools/census/inference_time/compile_scripts.py --link "$CARGO_TARGET_DIR" "$out/$1"
}
build_compiler base
git -C "$out/src" cherry-pick "$change"
for mode in first second final; do
    if [ "$mode" != final ]; then git -C "$out/src" apply "$nt/$mode.patch"; fi
    build_compiler "$mode"
    time timeout -k 3 45 taskset -c 6 python3 -B "$h/compare.py" --typed "$out/base" "$out/$mode"
    if [ "$mode" != final ]; then git -C "$out/src" apply --reverse "$nt/$mode.patch"; fi
done
for rev in "$base" "$(git -C "$out/src" rev-parse HEAD)"; do
    TMPDIR="$out" python3 -B "$nt/visits.py" "$out" "$rev" visits
    time timeout 45 taskset -c 6 python3 -B "$h/measure_phases.py" "$out/visits" --visits
done
git worktree remove "$out/src"
```

## 検査

- `cargo test --locked -j4 -p yu-core --features syntax,pdf --test script_aliases -- repeated_parameter_annotations`
  で追加した回帰 1 件が基準と変更後の両方で通過。分数の別名を付けた二つの引数に
  整数と分数を異なる順で渡し、値の変換、出力順、後続の不適合な引数の拒否を確認した。
- `cargo test --locked -p yu-core --features syntax,pdf --test script_aliases --test script_surface --test script_modules`
  はタプル参照の修正を含む版で 89 件、ローカル版で 84 件通過。
- `cargo test --locked -j4 -p yu-core --features syntax,pdf --lib --tests -- --test-threads=3`
  は前者で 1,997 件、後者で 1,992 件通過。ともに失敗 0 件、除外 12 件。
  `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` も両版で通過。
- 前者で次の検査を行い、18 編集で成功した 16 件の PDF と位置情報、失敗した 2 件の
  診断が一括処理と一致した。読み込んだモジュールだけを変える 2 件でも PDF が一致した。
  同じ変更後の処理系での差分実行と一括実行の比較であり、旧版との出力の全件照合はしていない。
- Lean の定義は変更していない。Lean ビルド、公理監査、JIT の検査は実施していない。

```bash
timeout -k 5 150 python3 -B tools/census/yumark_session.py \
    "$CARGO_TARGET_DIR/release/examples/math_pdf" \
    /usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf \
    "$(kpsewhich HaranoAjiMincho-Regular.otf)" "$(kpsewhich HaranoAjiGothic-Medium.otf)"
```
