# 型注釈とリスト表示が再帰関数の実行時間に与える影響

2026-12-18。基準 `1355419437`。報告の二条件を分離して調べた。元のプログラム全体と
計測条件は不明なので、[比較用のコード](measure.rs)を固定した。入力は `fib 26`。
計算量は引き続き指数時間で、メモ化は行わない。

## 実行経路

基準で `fib 5` をコンパイルして、`Script` のステップと検査済みの命令列を調べた。

- `my fib n` はスカラー関数にコンパイルされ、再帰の二辺は `Instruction::Invoke` になる。
  `say [1, 2]` を追加すると同じ関数のまま `Step::List` が現れ、全体の `WordPlan` を
  作れなくなる。基準では再帰呼び出しも全て一般 VM で処理していた。
- `my fib (n:int)` では、閉じた単項関数の候補を集める際に単独の識別子しか受理せず、
  括弧と型注釈の付いた引数が外れた。再帰呼び出しは `Step::Handler` の `Invoke` に
  なり、[Call::execute](../../../crates/yu-core/src/recursive/branch/vm/handlers/call.rs) が
  `Body::take` → `Snapshot::take` → `Snapshot::copy` を通って呼び出し元を退避する。
  元の報告での `perf` の順位は追試していない。

`3892a0e0a3` では、全体の `WordPlan` を作れない場合も、算術を含む公開関数群の
[閉じた呼び出し先](../../../crates/yu-core/src/recursive/branch/vm/word/prepare.rs)を調べる。
外部のレジスタを読む本体と未対応命令を含む本体を除く。対象外の本体があるときだけ
全入力タグの呼び出し表を合わせ、強連結成分とその呼び出し元に除外を伝える。
追加の準備時間と領域は公開関数の命令数と呼び出し表の大きさに対して線形。
非公開の初期化式は複製せず、再配置されたイメージは扱わない。
呼び出し先の判定は定数時間で、スカラー VM のスタックは実行中に再利用する。
表示、リスト、handler の実行状態と書き込みは一般 VM に残る。

`fd4f514a81` では、[単項関数の引数と戻り値](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/header.rs)
に数値の拡大を伴わない `int`、`bool`、`str` とそれらの別名を認める。
`cast` 宣言があるときの注釈付き関数、構造を持つ型や効果付きの引数は従来の経路に残す。
引数の制約はリンク時の既存の走査で付け、差分コンパイルでは解決した型も比較する。
[深さの決定と核の範囲](../../design/2026-12-18-scalar-depth.md)に従い、
閉じた再帰は注釈の有無を問わず初回呼び出しから深さを使う。

## 実行時間

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6、Rust 1.100.1、release、`syntax`、
両版ともネイティブ CLI と同じ mimalloc を用いた。[比較手順](compare.py)で版ごとに
1 プロセスを起動し、各入力を 1 回予熱して先後を交替しながら 3 組を測定した。
`Script::run` の開始から復帰までを計時する。ソース読み込み、コンパイル、
プロセス起動、端末の待ち時間を除き、出力先はバイト列。毎回、表示と結果を検査した。

[最初の試作](first.txt)では注釈を新しいローカル変数に付けた。
注釈付きの中央値は 171.585 → 19.092 ms、注釈なしは 17.322 → 16.716 ms。
引数を読むたびに使う同じ型変数に制約を付ければ、呼び出しごとに引数をもう 1 回
積まずに済む。最終版では既存の読み出しを利用し、[回帰テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/word_tests.rs)
で `fib` の注釈を変えても検査済みのイメージ全体が同じことを確認した。

[最終比較](results.txt)は基準版も測り直した。表は ms の中央値（最小〜最大）。
各ログでは入力名に続く二つの配列に基準と変更後の ns を記録した。

| 注釈 | `say [1, 2]` | `1355419437` | `fd4f514a81` | 中央値の変化 |
| --- | --- | ---: | ---: | ---: |
| なし | なし | 16.161（16.156〜16.170） | 16.589（16.459〜17.005） | +2.7% |
| なし | あり | 45.524（45.329〜47.759） | 16.889（16.695〜17.207） | −62.9% |
| あり | なし | 179.336（177.091〜180.894） | 16.769（16.517〜16.781） | −90.6% |
| あり | あり | 183.238（177.137〜185.906） | 17.516（16.858〜17.886） | −90.4% |

基準で遅かった 3 種類はどの組でも短縮した。注釈もリストもない例は全 3 組で
変更後がやや遅かった。最初の試作と最終版ではこの差の向きが異なる。
他のビルドも動く環境であり、2.7% の差が安定して残るかは未確認。
試作 2 起動 1.991 秒、最終版 2 起動 2.031 秒、計 4 起動 4.022 秒（ビルドを除く）。
コンパイル時間と他の関数での速度は測定していない。

## 検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked -j4` は成功。
- `cargo test --locked -j4 -p yu-core --lib --features syntax,pdf -- word_tests exclude_callers scalar_header_edits` は 11 件成功。
  相互再帰、表示順、除算の失敗、大きな整数、外部の値を読む関数を間接的に呼ぶ場合を含む。
  ヘッダだけを変える編集で差分コンパイルと一括コンパイルの型、イメージ、実行結果を比較した。
- `cargo test --locked -j4 -p yu-core --features syntax,pdf --lib --tests --no-fail-fast -- --test-threads=3`
  は 2,003 件成功、失敗 0 件、無視 12 件。
- [CLI の照合](verify.py)で通常 40 本と再帰の 8 例の型表示・実行結果、
  不正な注釈・呼び出し 3 例の診断が基準と一致した。再帰の 8 例で
  `--depth 4` は出力前に停止、`--depth 5` は成功した。
  旧版では `my fib (n:int)` が 4 でも成功した点はユーザーの決定に従って変更した。
- Lean の再検査、JIT と Wasm での実行は行っていない。

## 最終比較の再現

Linux で資料を含むリポジトリのルートから実行する。各ビルド先には 1 構成だけを置く。

```bash
set -eu
out=$(mktemp -d)
n="$PWD/notes/verification/2026-12-18-fib"
build_fib_measurement() {
    git worktree add --detach "$out/$1-src" "$2"
    (cd "$out/$1-src" && CARGO_TARGET_DIR="$out/$1-target" \
        cargo build --locked --release -j4 -p yu-core --features syntax --bin yulang)
    python3 -B "$n/compare.py" --link "$out/$1-target" "$out/$1"
    git worktree remove "$out/$1-src"
}
build_fib_measurement base 1355419437
build_fib_measurement candidate fd4f514a81
PYTHONPATH=tools/census/inference_time timeout -k 3 90 python3 -B "$n/verify.py" \
    "$out/base-target/release/yulang" "$out/candidate-target/release/yulang"
time timeout -k 3 90 taskset -c 6 python3 -B "$n/compare.py" "$out/base" "$out/candidate"
```
