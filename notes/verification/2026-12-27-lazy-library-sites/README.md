# 差分コンパイルで使う関数だけに本体の位置を付ける（2026-12-27）

1,024 関数の文書に独立した関数を一つ追加した。再帰ライブラリで既存の関数の本体を
開く件数を 1,024 件から実際に参照した `f1022` と `leaf` の 2 件に減らした。
局所編集の中央値は 1.320 ms から 1.204 ms になり、命令数は 16.3% 減った。
これは編集要求からコンパイルまでの結果で、プログラムの実行時間を含まない。
全文解析の対照では中央値が 3.3% 増え、系列間で差の向きが変わった。

## どこまで位置の確定を遅らせるか

[前回](../2026-12-27-deferred-slots/README.md)は、再利用した関数の定義を
初めて値として参照したときに組み立てるようにしていた。ただし、これより前に
[再帰ライブラリの拡張](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)
で、既存の各宣言について `BindingBody` とその右辺の位置付きノードを作成していた。

- [本体の照合](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/site.rs)
  には Rowan の位置を持たない green ノードを使う。検査済みの宣言の見出しと右辺を
  現在の文のものと照合し、見出しと本体の順序、本体に式が一つだけあることも検査する。
  ポインタが異なる場合は木の内容まで比較する。照合できないときは従来の候補収集に戻る。
- [関数の表](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion.rs)
  では名前から論理番号を引く。位置は番号ごとに保持し、再利用する関数には現在の宣言の
  位置だけを渡す。値の参照、検査、リンクで本体が必要になった時点でその宣言から式を
  一度だけ開く。コードをリンク先へ移した後も同じ位置を参照できる。
  追加した宣言や通常の解析で既に得た本体はそのまま使う。
- [再利用条件](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/deferred.rs)
  が揃う独立した関数の挿入では、ファイル末尾で追加分だけを検査すればよい。
  それ以外では未検査の関数を探すため全体を調べる。再帰の有無や使われ方によっては
  すべての関数の位置を開く。今回も全宣言の照合と呼び出し先の番号の更新は残る。

[関数宣言の規則](../../../spec/02-declarations.md)と
[差分計算の核](../../../lean/Yulang/Incremental.lean)での入力一致の条件は変えていない。
Rust のソース位置の管理と `QualifiedExecution.Incremental.Code.image_exact` の対応は
今回の証明対象に含めていない。

## 計測方法

変更前 `5107f78984` と、同じコミットに `489fce3b25` の差分だけを適用した版で
[paired_declaration_parse](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
を使った。先に `leaf`、それを呼ぶ関数 1,023 個、最後に `say (f1022 0)` を置く。
先頭、`f512` の直前、末尾のいずれかに `our extra y = false` を追加する。
局所解析で読むのはそれぞれ 34、59、33 バイト。対照は局所解析を無効化し、
20,421 バイトをすべて解析する。推論とコード生成のキャッシュは両条件で維持した。

一回の試行は検査済み文書に対する一回の `inspect_edit`。最初の名前索引の構築を含む。
比較用の通常コンパイル、型と実行イメージの照合、実行結果と出力の比較は区間外。
両条件で 1,024 成分を再利用し、追加分 1 成分だけを推論した。
両版とも局所解析の各試行で 1,024 件中 2 件の定義を組み立てた。
変更前の実装では拡張時に既存の全 1,024 件の本体を開く。変更後はテスト用のカウンタで、
既存の関数のうち本体の位置を初期化したのが 2 件だけだったことを確認した。カウンタの更新は計測に含む。

各プロセス内で各位置について、予熱 1 回、本測定 3 回。各ラウンドでは局所と全文を一度ずつ試し、順序を交互に入れ替えた。
表の値は中央値（最小–最大）、増減率は丸める前の中央値から求めた。

## 編集時間

CPU 8 に固定した二つのプロセスが 1 ラウンドずつ交代した。
[時計の記録](../2026-12-27-lazy-definitions/rounds.c)はラウンド最後のタイムスタンプを保存した後で相手を起こす。
[実行と検査](../2026-12-27-lazy-definitions/pairs.sh)ではテストが出力した経過時間と時計の記録を対応させ、
各ラウンドの全計測区間が完了してから次の版の計測区間が始まることを確認した。
奇数の系列では変更前を先に、偶数の系列では変更後を先に測定した。
各版について位置ごとに 12 回、全位置で 36 回の経過時間を ms で示す。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 1.306（0.992–1.834） | 1.185（1.006–1.884） | -9.2% |
| 局所・中央 | 1.265（1.107–1.640） | 1.243（1.091–1.787） | -1.7% |
| 局所・末尾 | 1.370（1.173–1.719） | 1.181（0.962–1.478） | -13.8% |
| 局所・全位置 | 1.320（0.992–1.834） | 1.204（0.962–1.884） | -8.8% |
| 全文・先頭 | 10.779（10.097–14.508） | 11.193（9.712–14.710） | +3.8% |
| 全文・中央 | 10.984（9.904–12.236） | 11.371（10.028–14.393） | +3.5% |
| 全文・末尾 | 10.771（9.724–14.425） | 10.891（9.834–11.713） | +1.1% |
| 全文・全位置 | 10.832（9.724–14.508） | 11.193（9.712–14.710） | +3.3% |

系列、位置、本測定の回が同じ試料を組にした。局所編集の経過時間は先頭で 12 組中 7 組、
中央と末尾で各 8 組、合計 36 組中 23 組で短縮した。各版の中央値の差は 8.8%、
各組で求めた短縮率の中央値は 4.5% だった。スレッド CPU 時間は 36 組中 24 組で短縮し、
中央値が 1.320 ms から 1.203 ms になった。

| 系列 | 条件 | 変更前（ms） | 変更後（ms） | 増減 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | 局所 | 1.311 | 1.230 | -6.2% | 5/9 |
| 1 | 全文 | 10.682 | 11.463 | +7.3% | 3/9 |
| 2 | 局所 | 1.356 | 1.200 | -11.5% | 6/9 |
| 2 | 全文 | 10.737 | 10.542 | -1.8% | 6/9 |
| 3 | 局所 | 1.394 | 1.156 | -17.0% | 7/9 |
| 3 | 全文 | 10.630 | 11.108 | +4.5% | 3/9 |
| 4 | 局所 | 1.285 | 1.256 | -2.3% | 5/9 |
| 4 | 全文 | 11.386 | 11.157 | -2.0% | 4/9 |

最初の 2 系列で局所編集の中央値が 8.3% 短縮し、全文解析では増減の向きが分かれたため、
両方の順序で再度測定した。後半の 2 系列では局所編集が 8.4% 短縮した。
全文解析は 36 組中 16 組で短縮し、各組の変化率の中央値は 2.1% の増加だった。
変更前を先に実行した系列で遅くなり、変更後を先に実行した系列では速くなった。
全文解析への影響はこの計測からは確定できない。

各系列の前後の `/proc/stat` から求めたシステム全体の非アイドル時間は論理 CPU 4.7–5.1 個分、
CPU 8 と同じ物理コアの CPU 9 の利用率は 0.6–2.5% だった。
[前回の測定](../2026-12-27-deferred-slots/README.md#編集時間)とは負荷が大きく異なるため、
効果の判定には今回の同じ基点からの比較を使った。

## 命令数とメモリ確保

Callgrind の Ir は百万命令単位。各版 1 プロセス、各位置 3 回、全位置 9 回。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 7.448（7.444–7.491） | 6.326（6.309–6.378） | -15.1% |
| 局所・中央 | 7.318（7.244–7.324） | 6.127（6.106–6.172） | -16.3% |
| 局所・末尾 | 6.662（6.629–6.684） | 5.560（5.539–5.565） | -16.5% |
| 局所・全位置 | 7.318（6.629–7.491） | 6.127（5.539–6.378） | -16.3% |
| 全文・先頭 | 111.456（111.401–111.458） | 111.355（111.315–111.371） | -0.1% |
| 全文・中央 | 109.027（108.996–109.045） | 108.954（108.951–108.968） | -0.1% |
| 全文・末尾 | 106.737（106.723–106.759） | 106.578（106.571–106.585） | -0.1% |
| 全文・全位置 | 109.027（106.723–111.458） | 108.954（106.571–111.371） | -0.1% |

中央への挿入の最初の本測定で、呼び出し先を含む命令数を調べた。
`callgrind_annotate --inclusive=yes --threshold=100 --auto=no "$run.cg.8"` による。
各行の区間は重なるため合計できない。

| 処理 | 変更前の Ir | 変更後の Ir | 増減 |
| --- | ---: | ---: | ---: |
| 編集全体 | 7,318,371 | 6,106,041 | -16.6% |
| コンパイル `compile_reporting` | 5,311,008 | 4,213,106 | -20.7% |
| 再帰ライブラリの構築 | 1,416,073 | 776,776 | -45.1% |
| 再帰ライブラリのオブジェクト列の解放 | 644,809 | 252,485 | -60.8% |
| Rowan のカーソル作成 `NodeData::new` | 894,922 | 315,181 | -64.8% |
| メモリの確保 | 1,392,315 | 867,274 | -37.7% |
| メモリの解放 | 607,981 | 233,822 | -61.5% |
| 見出しの処理と推論 | 1,097,943 | 1,093,477 | -0.4% |
| 局所解析 | 1,711,881 | 1,606,914 | -6.1% |
| うち識別子索引の構築 | 1,396,367 | 1,286,053 | -7.9% |
| 公開型の収集 | 667,368 | 669,245 | +0.3% |

前回は本体の最後の参照を手放す場所が変わり、再帰ライブラリ側で解放の費用が増えた。
今回は位置付きノードを作成する処理に加え、メモリの確保と解放も減った。
一方、[識別子索引](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/local.rs)
の構築は今回変更していない。初回の局所編集ではここに編集全体の約 21% を費やした。
この索引を引き継ぐ連続編集には同じ比率を適用できない。

メモリは別の 1 プロセスずつで各位置 3 回測定した。確保・再確保は
`malloc`、`calloc`、`realloc` の合計。要求バイト数は累積値である。

| 条件 | 確保・再確保の回数 | 増減 | 要求バイト数 | 増減 | 解放回数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 局所・先頭 | 6,772 → 4,727 | -30.20% | 1,264,224 → 1,125,224 | -10.99% | 3,613 → 1,568 |
| 局所・中央 | 6,874 → 4,829 | -29.75% | 1,268,659 → 1,129,659 | -10.96% | 3,710 → 1,665 |
| 局所・末尾 | 6,755 → 4,710 | -30.27% | 1,230,189 → 1,091,189 | -11.30% | 3,594 → 1,549 |
| 全文・先頭 | 160,404 → 160,395 | -0.01% | 9,878,029 → 9,624,485 | -2.57% | 156,143 → 156,143 |
| 全文・中央 | 151,690 → 151,681 | -0.01% | 9,434,721 → 9,181,177 | -2.69% | 147,428 → 147,428 |
| 全文・末尾 | 142,996 → 142,987 | -0.01% | 8,992,442 → 8,738,898 | -2.82% | 138,735 → 138,735 |

局所編集ではどの位置でも確保と解放がそれぞれ 2,045 回減り、累計の要求量が 139,000 バイト減った。
参照されない 1,022 件でそれぞれ 2 個の位置付きノードを作らずに済み、拡張時に保持していた
一時配列も一つ省いた。

全文解析では通常の候補収集を使う。関数の名前表には論理番号だけを保存し、
コードとソース位置の配列には候補数分の容量を最初に確保するようにした。
この条件ではどの位置でも再確保が 9 回、累計の要求量が 253,544 バイト減った。
いずれの要求量も、ピーク時の使用量やプロセスの常駐メモリ量とは異なる。

合計 12 プロセスで、各プロセスの経過時間の合計は 110.159 秒。交代測定の重複を除き、
各系列の準備と照合を含めた計測時間の合計は 105.138 秒。ビルドと別途の回帰検査は除いた。

## 正しさの検査

計測とリリース版の検査は `5107f78984` を共通の基点とした。作業中に
`origin/main` が進んだため、`6389752b35` に変更を載せ直し、計測版との
差分の一致を確認してデバッグ版、照合プログラム、ワークスペースの検査を実行した。
その後、WebAssembly 向けの依存関係を更新した `8cd7ee2c39` に同じ差分を載せ直した。
今回のネイティブ環境で `cargo tree --locked -p yu-core --features syntax -e features` の
出力が移行前後で一致した。下記の単体テスト 96 件と整形、依存関係、ワークスペースの検査を
再実行した。WebAssembly での実行時間は計測していない。

- [本体を開いた件数](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/edges.rs)
  は型の公開のみで 0 件、同じ関数の反復参照で 1 件、間接呼び出しで 3 件だった。
- [リンク後の位置](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)
  は同じ右辺を持つ二つの関数の間に式と `our café z = 9` がある例で検査した。
  先頭と挿入後の両方の本体が新しい文書に属し、未検査の関数をリンクした後も
  その関数の位置と別の位置を識別できる。追加分の検査だけでは既存の本体を一つも開かなかった。
- [全関数の参照](../2026-12-27-deferred-slots/positions.rs)では 5、50、112 関数を宣言前と宣言後にそれぞれ呼ぶ。
  各文書で 5 回ずつ未定義名を含む挿入の診断を照合し、同じ位置への正しい宣言で再試行した。
  15 回の成功で延べ 865 成分を再利用した。公開される名前と順序、型、実行結果、
  延べ 1,670 回の呼び出しの出力が通常コンパイルと一致した。
- [呼び出し先の変更](../2026-12-27-lazy-definitions/callers.rs)は 2、9、31 段で公開・非公開の関数を使い分け、
  90 回の編集で公開型と名前の順序、実行結果と出力が通常コンパイルと一致した。
  未使用の関数に未定義名がある 18 回は診断も一致して元の文書を維持した。
  独立した追加 54 回で延べ 864 成分を再利用した。
- [連続編集](../2026-12-27-incremental-scans/series.rs)では括弧の深さ 0、5、13、24 で各 48 回、失敗と再試行を組にした。
  未定義名を含む 192 回は通常コンパイルと同じ診断で、直前のソースとキャッシュ件数を維持した。
  修正後の 192 回はすべて局所解析になり、型、実行結果、出力が通常コンパイルと一致した。
  各回 1 成分だけ推論し、延べ 4,896 成分を再利用した。
- [再帰の照合](../2026-12-27-incremental-library/closure.rs)は 768 編集、3,840 実行、
  [綴りの照合](../2026-12-27-linked-headers/spellings.rs)は 156 系列で成功 1,196 件、
  診断 346 件。後者の循環を含む 32 件は実行深さを制限した。
  このほか、以前の作業用プログラムで同名の挿入と復旧 110 組、改行境界 684 系列、
  関数の連鎖 3,780 件、位置の移動に関する成功 84 件と診断 14 件を照合した。
- デバッグ版の対象テスト 405 件、リリース版の対象テスト 79 件が成功。
  `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が成功した。
  全テストと Lean は実行していない。既存の `tex_symbols.rs` の関数 `letter` が未使用という警告が残る。

## 再現

WSL2 Linux x86_64、Core i7-12700、rustc 1.100.1、glibc 2.43、Valgrind 3.26.0。
[命令数](../2026-12-27-library-reuse/README.md#検査と再現)、
[メモリ確保](../2026-12-27-file-table/README.md#再現)の手順を使った。
時間は下記の交代手順で測定した。照合プログラムでは、今回のビルドで作成した
`yu-core` の rlib を一つだけ含む専用の `CARGO_TARGET_DIR` を使用した。

```bash
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/dev"
export YULANG_CACHE=off CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
timeout 1400 cargo test --locked -p yu-core --features syntax --lib -- 'rows::incremental::' 'rows::retry::' 'branch::recursion::objects::' 'bindings::parameter_shape::' 'repl::tests::' 'recursive::graph::tests::' 'script::editor::session::' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_incremental --test cli_repl --test scalar_syntax --test recursive_case --test script_reexports --test script_aliases -- --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_rows -- 'callback_parents::' 'annotations::' 'lexical::' 'stored_arrows::' 'stored::' 'exports::' 'ordered::' 'modules::' 'symbols::' 'higher_kind' --test-threads=1
timeout 1000 cargo test --locked -p yu-core --features syntax --test script_modules -- 'lexical_parents_and_qualified_exports_are_distinct' 'linked_curried_scalar_results_are_checked_after_shadowing' 'private_product_bindings' 'a_module_function_reads_both_fields' 'flat_scalar_range_alias' 'qualified' 'reexport' 'band::' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_order --test script_poly -- --test-threads=1
timeout 1000 cargo test --locked -p yu-core --features syntax --test script_weak --test script_stored_arrows --test script_imports -- --test-threads=1
cargo fmt --check
cargo xtask check-graph
timeout 1200 cargo check --workspace --locked
CARGO_TARGET_DIR="$out/after-release" timeout 2100 cargo test --locked --release -p yu-core --features syntax --lib -- 'rows::incremental::' 'rows::retry::' 'bindings::parameter_shape::' 'branch::recursion::objects::' --test-threads=1

dir="$CARGO_TARGET_DIR/debug/build"
lib=$(find "$dir" -name 'libyu_core-*.rlib' | head -1)
dep=()
for d in "$dir"/*/*/out; do dep+=("-L" "dependency=$d"); done
rustc --edition 2024 notes/verification/2026-12-27-incremental-library/closure.rs \
  "${dep[@]}" --extern yu_core="$lib" -o "$out/closure"
timeout 260 "$out/closure"
rustc --edition 2024 notes/verification/2026-12-27-linked-headers/spellings.rs \
  "${dep[@]}" --extern yu_core="$lib" -o "$out/spellings"
timeout 90 "$out/spellings"
rustc --edition 2024 notes/verification/2026-12-27-incremental-scans/series.rs \
  "${dep[@]}" --extern yu_core="$lib" -o "$out/series"
timeout 150 "$out/series"
where=notes/verification/2026-12-27-lazy-definitions
rustc --edition 2024 "$where/callers.rs" "${dep[@]}" --extern yu_core="$lib" -o "$out/callers"
timeout 150 "$out/callers"
rustc --edition 2024 notes/verification/2026-12-27-deferred-slots/positions.rs \
  "${dep[@]}" --extern yu_core="$lib" -o "$out/positions"
timeout 150 "$out/positions"
```

`before` と `after` はそれぞれの worktree から `cargo test --locked --release -p yu-core --features syntax --lib --no-run`
で作成したテスト実行ファイルの絶対パス。計測の記録先は空のディレクトリを使う。

```bash
samples=$(mktemp -d)
for series in 1 2 3 4; do
    bash "$where/pairs.sh" "$samples" "$series" "$before" "$after"
done
```

- [時間](samples.txt)は系列、版、位置、回、順番、局所解析の有無、解析バイト数、編集・構文木構築・
  索引構築済みの構文木構築の各経過時間、同じ 3 区間のスレッド CPU 時間の順。単位は ns。
  回が 0 の行は予熱。対照で計測しない欄は 0 または `-`。
- [命令数](instructions.txt)は版、位置、回、順番、局所解析の有無、Ir の順。
- [確保回数](allocations.txt)は同じ先頭 5 列に続けて、`malloc`、`calloc`、`realloc`、
  非 null の `free` の各回数、要求したバイト数を記録した。
