# 行ごとの式、有限の全解列挙と Cranelift の比較

2026-12-20。基点 `43dd76a480`、検査した実装 `1c667c9c2f`。
[計画](../plan/2026-12-20-data.md)に挙げた五つの作業の初回検証。
既存の[式](../../spec/03-expressions.md)、[並び](../../spec/04b-arrays.md)、
[効果と再開](../../spec/05-effects.md)の範囲内で、コンパイル済みの命令を選別する。
言語に新しい構文や効果を追加していない。

## 何を置き換えたか

1. [行ごとの式](../../crates/yu-core/src/recursive/branch/vm/sum/row.rs)では、
   列、定数、加減乗算からなる式を型別の後置記法に変換する。非公開の一時値を
   評価と逆の順に一度ずつ消費できることを確かめ、共有部分を複製しない。
   整数では各演算のあふれを検査し、必要な式を多倍長で計算し直す。
   binary64 では演算の括弧と行順を保つ。
2. [例 18](../../examples/18_row_expressions.yu)は正の観測値の件数、予測値との積和、
   残差平方和を求める。`fold` と `for` がともに `(3, 170, 429)` を返す。
   ガードのない積和も対象にした。集計は最終行を通常の VM に残す。
   [数値列の map](../../crates/yu-core/src/recursive/branch/vm/sum/project.rs)は
   標準ライブラリで既に評価した最初の結果を保持し、残る要素を一つの列に書く。
3. [有限の全解列挙](../../crates/yu-core/src/recursive/branch/vm/sum/collect.rs)は
   連続した整数列一つの `each`、整数定数との比較による `guard`、純粋な整数式、
   `nondet::list` の両方の節と再開の順序まで一致したとき、左から走査する。
   選択の順序と重複は保存し、全件棄却なら空列を返す。`once`、入れ子、出力を伴う本体、
   認識できない命令列は元のハンドラで処理する。成功列は実体化する。
4. [Cranelift](../../crates/yu-core/src/recursive/branch/vm/sum/native.rs) は
   64 ビットで `jit` を有効にした場合の整数 `map` に限定した。要素数 65,536 以上、
   式の命令数 256 以下を暫定条件とした。入力と同じ長さの非共有の出力を用意し、
   先頭を除く範囲を機械語に渡す。あふれた場合は途中結果を捨て、
   先頭を残して残りを VM の式評価器でやり直す。生成したコードを呼び出し後に解放する。
   コンパイルに失敗してエラーが返った場合も VM に戻る。永続キャッシュは持たない。
5. [節の候補](../../crates/yu-core/src/recursive/branch/vm/handlers/evidence.rs)は、
   検査中の命令走査で複数の節を持つハンドラの最初の該当節を操作別に記録する。
   実行中のフレームを保存せず、現在のフレームが有効で見えていて、
   所有者と操作が一致し、探索開始位置が先頭の場合だけ参照する。
   パターンの再試行は残りの節を調べる。隠蔽、shallow な再開、保護された操作の扱いは
   動的な探索に残る。[範囲の配列](../../crates/yu-core/src/recursive/branch/vm/lists/integers.rs)では
   古い値を選択や停止中の計算のために保存した後、同じ長さの列全体に限り、
   ノードと格納領域の両方で `Rc::get_mut` が成功すれば領域を再利用する。
   展開済みの値のキャッシュは捨てる。これらは [設計上の参照先](../plan/2026-12-20-data.md)
   から取り入れた局所的な最適化である。

## 核と実装の境界

- [RowExpression](../../lean/Yulang/RowExpression.lean) の `emit_eq` は二項演算の
  指定された順での評価、`checked_eq` と `run_eq` は成功した検査付き計算、
  `evaluate_eq` は再評価を含む整数の式の結果を扱う。
- [OrderedLoops](../../lean/Yulang/OrderedLoops.lean) の `seed_eq` は先頭を残す
  `map` の等式、`answers_eq` は有限な成功列と `filter` 後の `map` の一致を扱う。
  `pass_eq` は候補が固定した節表の先頭検索結果であるという前提での局所的な等式。
  `fill_eq` と `recycle_eq` は保持値と新しい列の論理的な内容を扱う。
- [公理監査](../../lean/Audit.lean)で `seed_eq`、`pass_eq` に公理依存はない。
  `emit_eq` と `answers_eq` は `propext`、残る五つは `propext` と `Quot.sound` に依存する。
  Rust の認識条件、機械語、物理的な所有権、任意の継続を含むプログラム全体と
  この核の対応には未証明の部分がある。
- [差分テスト](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests.rs)で
  同じスクリプトの変換前の先頭命令を復元し、全解列挙の計画または節の候補も
  対象別に外して出力と結果を比べた。整数の途中のあふれ、浮動小数点の順序、
  二度の再開、外側への引き渡し、パターン不一致、選択の巻き戻し、部分列を含む。
  節の候補と領域再利用の速度は未計測。

## 100 万要素の比較

通常実行で行ごとの VM 命令が占める費用と、型付きの式を機械語にする追加効果を調べた。
[比較方法](../../tools/script-time/README.md)に沿い、0 以上 100 万未満の整数を
`x*x+3` に写して合計した。3 通りとも入力列と変換後の列を作る。固定した式に対して
走査時間と列の領域は行数に比例する。各回の合計は `333332833336500000`、
標準出力は空。JIT の成功回数は JIT 使用時に 1 回、ほかは 0 回であることを確認した。

Core i7-12700、WSL2 Linux 6.18.58.1、CPU 8、rustc 1.100.1、release。
同じプロセスで同じコンパイル済みスクリプトを使った。計測区間は列の作成から結果の
文字列取得まで。JIT の生成と解放は含む。プロセスの起動、スクリプトのコンパイル、
テスト用の命令の切り替えと期待値の照合は区間の外に置いた。

| 実行方法 | 中央値 (ms) | 最小–最大 (ms) | 通常 VM との時間比（通常 ÷ 各方式） |
| --- | ---: | ---: | ---: |
| 通常 VM（両方のループを復元） | 478.727 | 473.579–481.161 | 1.0 |
| 最適化した VM | 9.996 | 9.769–10.262 | 47.9 |
| 最適化した VM と整数 map の JIT | 4.109 | 3.124–4.161 | 116.5 |

予熱 1 組と順番を変えた本計測 3 組。計測プロセス 1 起動、全体で 2.08 秒、
全体のピーク RSS は 232,064 KiB。方式別のメモリ使用量は分離していない。
同じ VM で `map` の JIT を加えた効果は中央値の比で 2.43 倍だった。
この入力では生成費用を含めても短縮が見られたため、任意機能として残した。
小さい列で得になる境界、別の式、実ファイル、他言語との比較は未検証。

## 検査の再現

作業ツリーの隣の `target` を共用した。次の `bin` は release 版のライブラリテストの
実行ファイルである。計測用の 1 件は通常のテストから除き、単独で実行した。

```sh
export CARGO_TARGET_DIR="$(dirname "$PWD")/target" CARGO_BUILD_JOBS=3
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
run=$(cargo test --locked --release -p yu-core --features syntax,jit --lib -- \
  word_tests:: recursive::branch::vm::sum:: recursive::branch::vm::lists::integers:: --test-threads=3 2>&1)
bin=$(printf '%s\n' "$run" | sed -n 's@^ *Running unittests src/lib.rs (\(.*\))$@\1@p')
test -x "$bin" || exit 1
/usr/bin/time -f 'wall_s=%e peak_kib=%M' timeout 540 taskset -c 8 "$bin" \
  --ignored --nocapture --test-threads=1 compare_row_backends
timeout 360 cargo test --locked -p yu-core --features syntax --lib -- \
  word_tests:: arrays:: recursive::branch::vm::lists:: recursive::branch::vm::sum:: \
  recursive::branch::vm::select:: recursive::branch::vm::handlers:: \
  script::centers:: script::rows::library:: script::host::chunk:: --test-threads=3
timeout 860 cargo test --locked -p yu-core --features syntax --no-fail-fast \
  --test script_arrays --test script_file_chunks --test script_lists \
  --test script_list_ports --test script_list_view --test script_text \
  --test script_file_at --test script_file --test script_ambient \
  --test script_weak --test script_rows --test script_surface \
  --test script_casts --test script_imports --test script_modules \
  --test script_layout --test script_handlers --test script_aliases \
  --test script_apply --test union_numbers --test script_resumed_hygiene \
  --test script_reference_annotations --test index_library --test union_index \
  --test list_builder --test list_program --test script_queue \
  --test script_choice --test script_handler_state --test script_order -- --test-threads=3
timeout 460 cargo test --locked --release -p yu-core --features syntax,jit --test jit
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --no-default-features
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

release で対象 37 件、比較 1 件、既存 JIT 4 件、通常構成で対象 91 件と
結合テスト 30 本の 1,293 件が通った。構成間で重複するテストがある。
整形、依存関係、ワークスペース、既定機能なしの検査に加え、Lean のビルド、
公理監査と [Lean CI](../../.github/workflows/lean.yml) の実行例 24 本が通った。
Rust ワークスペース全体のテストは実行していない。
