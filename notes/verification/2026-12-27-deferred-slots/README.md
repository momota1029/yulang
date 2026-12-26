# 差分コンパイルで遅延構築の索引と本体カーソルの複製を省く（2026-12-27）

1,024 関数の文書に独立した関数を一つ挿入する局所編集で、編集からコンパイルまでの
経過時間の中央値は 5.384 ms から 4.425 ms に短縮した。実行命令数の中央値は 14.0% 減り、
累計のメモリ要求量は 1 回につき 86,128 バイト減った。
測定の対象は `Incremental::inspect_edit`。Yulang のプログラムを実行する時間は区間に含まない。

## 再利用する情報

[前回](../2026-12-27-lazy-definitions/README.md)は、型検査済みの関数を初回の参照時に
組み立てるようにした。この時点では参照されない関数にも旧版の宣言と型の参照カウント操作、
文と本体のカーソルの複製、キーから文番号を引く表と検査済みの本体の集合の構築が発生していた。

[関数宣言の規則](../../../spec/02-declarations.md)と
[核の差分計算](../../../lean/Yulang/Incremental.lean)の入力一致の条件は変えていない。
標準プレリュードを使う単一の文書で、未出の名前を持つ独立した関数を一つ追加する場合を扱う。
Rust の実装と `QualifiedExecution.Incremental.exact` の対応は今回の証明対象に含めていない。

- [遅延構築の表](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/deferred.rs)
  は旧版の宣言と型スキームをコンパイル中だけ借りる。すべての旧成分が単独の関数で、
  文の green ノード、依存先の順と重複、保存済みの型スキームの同一性まで一致することを検査する。
  [公開処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental.rs)
  で旧版から成分を移すのは成功して借用を終えた後に限る。名前表への挿入は引き続き失敗時に取り消す。
- [名前解決](../../../crates/yu-core/src/effect/nominal/syntax/modules.rs)の結果のキーと
  現在の文書でその名前を持つ唯一の束縛のキーが一致したとき、その文番号で値を引く。
  参照時の名前検索は残る。初回だけ現在の文と本体から定義を作り、以降は同じ定義を使う。
  [公開型](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)の収集には
  見出しの文番号を渡す。文番号には式や REPL の区切りを含む。
- [再帰ライブラリの拡張](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)
  が成功し、単一引数の関数に一つずつソース順に論理番号が割り当てられ、再帰を含まない場合に限る。
  この番号は式や区切りを含まない。[未検査の定義の処理](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion.rs)
  では追加した論理番号の本体だけを照合する。未使用でも未検査なら従来どおりリンクする。
  遅延構築の条件が成立しない場合は全体を検査する。

入力の照合、グラフの更新、公開型の出力は引き続き文書の大きさに依存する。

## 計測方法

変更前 `1f793d71f4` と、同じコミットに `ec3c7c49df` の差分だけを適用した版で
[paired_declaration_parse](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
を使った。先に `leaf`、それを呼ぶ関数 1,023 個、最後に `say (f1022 0)` を置く。
先頭、`f512` の直前、末尾のいずれかに `our extra y = false` を追加する。
局所解析で読むのはそれぞれ 34、59、33 バイト。対照は局所解析を無効化し、
20,421 バイトをすべて解析する。推論とコード生成のキャッシュは両条件で維持した。

一回の試行は検査済み文書に対する一回の `inspect_edit`。最初の名前索引の構築を含む。
比較用の通常コンパイル、型と実行イメージの照合、実行結果と出力の比較は区間外。
両条件で 1,024 成分を再利用し、追加分 1 成分だけを推論した。
両版ともテストビルドで遅延対象と構築の回数を数えた。局所解析の各回で 1,024 件中
2 件だけを組み立てたことを検査した。このカウンタの更新費用も計測区間に含む。

1 プロセス内で各位置について、予熱 1 回、本測定 3 回。各ラウンドでは局所と全文を一度ずつ試し、順序を交互に入れ替えた。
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
| 局所・先頭 | 5.192（4.464–18.280） | 4.380（3.782–13.464） | -15.6% |
| 局所・中央 | 5.344（4.252–8.366） | 4.549（4.001–8.564） | -14.9% |
| 局所・末尾 | 6.362（4.254–14.965） | 3.959（3.159–8.515） | -37.8% |
| 局所・全位置 | 5.384（4.252–18.280） | 4.425（3.159–13.464） | -17.8% |
| 全文・先頭 | 42.175（34.480–67.521） | 38.810（32.217–55.565） | -8.0% |
| 全文・中央 | 37.448（30.609–48.645） | 42.413（30.925–67.533） | +13.3% |
| 全文・末尾 | 47.752（34.947–85.653） | 36.988（32.953–50.109） | -22.5% |
| 全文・全位置 | 40.814（30.609–85.653） | 38.238（30.925–67.533） | -6.3% |

系列、挿入位置、本測定の回が同じ試料を組にした。局所編集では 36 組中 29 組で短縮した。
先頭で 12 組中 9 組、中央で 8 組、末尾で 12 組だった。
スレッド CPU 時間は 36 組中 31 組で短縮し、中央値は 5.231 ms から 4.390 ms になった。

| 系列 | 条件 | 変更前（ms） | 変更後（ms） | 増減 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | 局所 | 5.117 | 4.376 | -14.5% | 7/9 |
| 1 | 全文 | 42.304 | 36.826 | -12.9% | 6/9 |
| 2 | 局所 | 5.159 | 4.607 | -10.7% | 6/9 |
| 2 | 全文 | 38.260 | 36.136 | -5.6% | 6/9 |
| 3 | 局所 | 5.528 | 4.218 | -23.7% | 9/9 |
| 3 | 全文 | 40.384 | 42.609 | +5.5% | 5/9 |
| 4 | 局所 | 5.488 | 5.161 | -6.0% | 7/9 |
| 4 | 全文 | 41.756 | 41.650 | -0.3% | 4/9 |

最初の 2 系列で局所編集の中央値が 11.6% 短縮したが、中央では短縮したのが 6 組中 3 組にとどまり、
全文解析の対照でも中央値が 8.9% 短縮した。ばらつきが大きいため両方の順序をもう一度ずつ測った。
後半の 2 系列では局所編集が 21.8% 短縮し、全文解析は 3.2% 遅くなった。
全文解析はスレッド CPU 時間でも全 36 組中 17 組の短縮で、安定した改善を確認できなかった。

系列の前後の `/proc/stat` から求めたシステム全体の非アイドル時間は論理 CPU 19.7–19.9 個分、
CPU 8 と同じ物理コアの CPU 9 の利用率は 97.6–99.5% だった。並行ビルド中の計測なので、
異なる負荷で得た絶対時間を直接比較せず、同一の系列内での比較と命令数を併用した。

## 命令数とメモリ確保

Callgrind の Ir は百万命令単位。各版 1 プロセス、各位置 3 回、全位置 9 回。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 8.502（8.494–8.568） | 7.356（7.354–7.361） | -13.5% |
| 局所・中央 | 8.322（8.316–8.323） | 7.159（7.150–7.209） | -14.0% |
| 局所・末尾 | 7.740（7.732–7.757） | 6.622（6.621–6.627） | -14.4% |
| 局所・全位置 | 8.322（7.732–8.568） | 7.159（6.621–7.361） | -14.0% |
| 全文・先頭 | 111.399（111.352–111.423） | 111.259（111.237–111.310） | -0.1% |
| 全文・中央 | 108.986（108.974–109.048） | 108.928（108.876–108.958） | -0.1% |
| 全文・末尾 | 106.663（106.566–106.696） | 106.585（106.572–106.591） | -0.1% |
| 全文・全位置 | 108.986（106.566–111.423） | 108.928（106.572–111.310） | -0.1% |

中央への挿入の最初の本測定で、呼び出し先を含む命令数を調べた。
`callgrind_annotate --inclusive=yes --threshold=100 --auto=no "$run.cg.8"` による。
各行の区間は重なる。関数のインライン化で集計先が変わる場合もある。

| 処理 | 変更前の Ir | 変更後の Ir | 増減 |
| --- | ---: | ---: | ---: |
| 編集全体 | 8,315,882 | 7,149,792 | -14.0% |
| 見出しの処理と推論 | 1,748,513 | 1,094,687 | -37.4% |
| うち遅延の条件照合と表の作成 | 1,203,311 | 548,997 | -54.4% |
| 遅延用の表の解放 | 653,698 | 10,363 | -98.4% |
| 再帰ライブラリのオブジェクト列の解放 | 29,050 | 644,787 | +2,119.6% |
| 上記 2 箇所の解放の合計 | 682,748 | 655,150 | -4.0% |
| 局所解析 | 1,663,846 | 1,606,924 | -3.4% |
| うち識別子索引の構築 | 1,348,002 | 1,286,042 | -4.6% |
| 再帰ライブラリの構築 | 1,413,382 | 1,417,536 | +0.3% |
| Rowan のカーソル作成 `NodeData::new` | 894,109 | 894,469 | 0.0% |

遅延用の表が本体のカーソルを保持しなくなり、最後の参照を手放す場所が変わった。
遅延用の表の解放だけを見れば 643,335 命令減ったが、再帰ライブラリの
オブジェクト列の解放は 615,737 命令増えた。合計の削減は 27,598 命令にとどまる。

この回では、検査済みの本体の処理は `Library::complete` の 189,070 命令から
`complete_added` の 124 命令になった。公開型の取得は、旧版の `Deferred::scheme` が
289,479 命令、新版の分岐全体を含む `Driver::export_scheme` が 37,224 命令だった。
引き続き、[再帰ライブラリの拡張](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)
では、未使用の関数を含む全件の本体のカーソルを作成している。

メモリの確保は別の 1 プロセスずつで各位置 3 回。確保・再確保は
`malloc`、`calloc`、`realloc` の合計。要求バイト数は累積値である。

| 条件 | 確保・再確保の回数 | 増減 | 要求バイト数 | 増減 | 解放回数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 局所・先頭 | 6,774 → 6,772 | -0.03% | 1,350,344 → 1,264,216 | -6.38% | 3,615 → 3,613 |
| 局所・中央 | 6,876 → 6,874 | -0.03% | 1,354,779 → 1,268,651 | -6.36% | 3,712 → 3,710 |
| 局所・末尾 | 6,757 → 6,755 | -0.03% | 1,316,309 → 1,230,181 | -6.54% | 3,596 → 3,594 |
| 全文・先頭 | 160,404 → 160,404 | 0.00% | 9,878,021 → 9,878,021 | 0.00% | 156,143 → 156,143 |
| 全文・中央 | 151,690 → 151,690 | 0.00% | 9,434,713 → 9,434,713 | 0.00% | 147,428 → 147,428 |
| 全文・末尾 | 142,996 → 142,996 | 0.00% | 8,992,434 → 8,992,434 | 0.00% | 138,735 → 138,735 |

局所編集では各位置で確保・再確保と解放が各 2 回減り、累計の要求量が 86,128 バイト減った。
この削減にはキーから文番号を引く表と、検査済み本体の集合を省いたことが寄与する。
全文解析では確保・再確保、解放の回数と要求量が一致した。

合計 12 プロセス。各プロセスの経過時間の合計が 314.796 秒、交代測定の重複を除き、
各系列の準備と照合を含めた計測の所要時間の合計は 297.815 秒。ビルドと別途の回帰検査は除いた。

## 正しさの検査

- [単体テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/edges.rs)
  は前方参照、非公開の関数、式が混在する文書で、未定義名を含む挿入の失敗後に
  同じ位置への挿入をやり直した。名前表の復旧、定義の構築数、グラフと通常コンパイルの一致を調べた。
  [ライブラリの検査](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)
  では、式を挟んだ挿入で、検査済み、未検査、リンク済みの 3 通りについて
  リンク後のアドレスとソース位置を全体の検査と照合した。
- [全関数の参照](positions.rs)では 5、50、112 関数を宣言前と宣言後にそれぞれ呼ぶ。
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
- デバッグ版の対象テスト 376 件、リリース版の対象テスト 78 件が成功。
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
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_order --test script_poly -- 'forward_' 'unused_' 'recursive_' 'earlier_' 'roots_dependencies' 'initializers' 'shadow' 'constructor' --test-threads=1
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
