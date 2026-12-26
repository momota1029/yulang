# 差分コンパイルで関数の定義を初回の参照時に組み立てる（2026-12-27）

1,024 関数の文書へ独立した関数を一つ挿入したとき、既存の関数のうち
`f1022` と `leaf` の 2 件だけを再構築した。局所編集の経過時間の中央値は
6.457 ms から 4.854 ms に短縮し、命令数の中央値は 21.9% 減った。
これは編集とコンパイルを対象とした計測である。

## 適用範囲と検査

[関数宣言の規則](../../../spec/02-declarations.md)と
[核の差分計算](../../../lean/Yulang/Incremental.lean)の入力一致という条件は変えていない。
対象は、標準プレリュードを使う単一の文書で、新しい名前の独立した関数を一つ追加する場合。
型検査が済んだ定義の構築時点を変え、解放するまでの期間を一回のコンパイル内に限った。
Rust の実装と `QualifiedExecution.Incremental.exact` の対応は今回の証明対象に含めていない。

1. [再利用の判定](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/deferred.rs)
   は旧文書に新しい名前が出現せず、追加した関数の本体にもファイル内の名前が出現しないことを必要とする。
   これに加え、同名の束縛がなく、再帰ライブラリの拡張で単一引数の関数がすべて揃い、
   再帰を含まず、一緒に推論するメソッドがない場合だけを扱う。
2. 旧版のすべての関数が単独の強連結成分を作り、保存可能な型スキームを持つことを要求する。
   現在の文と保存済みの文の green ノードの同一性を検査する。各参照について、旧版の参照先と
   照合用に記録された番号、型スキームの同一性、出現順、重複数が合うことを確かめる。
   一つでも外れれば、通常の見出し処理に戻る。
3. [見出しの処理](../../../crates/yu-core/src/effect/nominal/syntax/script/linked.rs)
   では新しい関数を未使用でも検査する。単独の関数の番号 0 を文書内の関数番号に戻し、
   既存のグラフを拡張する。式や REPL の区切りは関数番号を消費しない。失敗時は従来どおり
   追加した名前を取り消し、前回成功時の表を維持する。
4. [名前の解決と公開型の収集](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)
   には現在の文書で確定したキーを使う。初めて値を読むときだけ現在の本体と引数位置を持つ
   `Definition` を作り、同じキーへの再参照では同じ定義を返す。公開型は保存済みのスキームから
   取得する。未使用の定義の検査にも現在の本体位置を渡す。

全関数の入力照合、グラフの更新、公開型の出力は残る。今回減るのは既存の関数のうち、
コンパイル中に値として参照されなかったものを組み立てる費用である。

## 計測方法

変更前 `bad7aa9483` と、同じコミットに `662fbd4d80` の差分だけを適用した版で
[paired_declaration_parse](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
を使った。先に `leaf`、それを呼ぶ関数 1,023 個、最後に `say (f1022 0)` を置く。
先頭、`f512` の直前、末尾のいずれかに `our extra y = false` を追加する。
局所解析で読むのはそれぞれ 34、59、33 バイト。対照は局所解析を無効化し、
20,421 バイトをすべて解析する。推論とコード生成のキャッシュは両条件で維持した。

一回の試行は検査済み文書に対する一回の `inspect_edit`。最初の名前索引の構築を含む。
比較用の通常コンパイル、型と実行イメージの照合、実行結果と出力の比較は区間外。
両条件で 1,024 成分を再利用し、追加分 1 成分だけを推論した。
変更後はテストビルドで遅延対象と構築の回数を数えた。局所解析の各回で 1,024 件中
2 件だけを組み立てたことを検査した。このカウンタの更新費用も計測区間に含む。

各版・各位置について、予熱 1 回、本測定 3 回。各ラウンドでは局所と全文を一度ずつ試し、順序を交互に入れ替えた。
表の値は中央値（最小–最大）、増減率は丸める前の中央値から求めた。

## 編集時間

CPU 8 に固定した二つのプロセスが 1 ラウンドずつ交代した。
[時計の記録](rounds.c)はラウンド最後のタイムスタンプを保存した後で相手を起こす。
[実行と検査](pairs.sh)ではテストが出力した経過時間と時計の記録を対応させ、
各ラウンドの全計測区間が完了してから次の版の計測区間が始まることを確認した。
奇数の系列では変更前を先に、偶数の系列では変更後を先に測定した。
各版について位置ごとに 12 回、全位置で 36 回の経過時間を ms で示す。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 6.659（4.484–11.773） | 5.716（4.059–10.933） | -14.2% |
| 局所・中央 | 7.056（5.095–13.325） | 4.992（4.031–6.729） | -29.3% |
| 局所・末尾 | 5.918（3.734–11.965） | 4.625（3.973–9.237） | -21.8% |
| 局所・全位置 | 6.457（3.734–13.325） | 4.854（3.973–10.933） | -24.8% |
| 全文・先頭 | 34.671（27.988–56.346） | 31.253（26.823–53.108） | -9.9% |
| 全文・中央 | 35.767（20.401–42.624） | 35.968（25.791–51.730） | +0.6% |
| 全文・末尾 | 31.615（25.230–90.606） | 32.692（24.505–44.691） | +3.4% |
| 全文・全位置 | 34.451（20.401–90.606） | 33.683（24.505–53.108） | -2.2% |

局所編集では 36 組中 28 組で短縮した。先頭で 12 組中 8 組、中央で 11 組、末尾で 9 組。
スレッド CPU 時間の中央値も 6.338 ms から 4.747 ms になった。
系列、挿入位置、本測定の回が同じ試料を組にした。

| 系列 | 条件 | 変更前（ms） | 変更後（ms） | 増減 | 短縮した組 |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | 局所 | 5.990 | 4.817 | -19.6% | 6/9 |
| 1 | 全文 | 27.547 | 29.191 | +6.0% | 4/9 |
| 2 | 局所 | 7.215 | 4.679 | -35.1% | 8/9 |
| 2 | 全文 | 31.867 | 35.382 | +11.0% | 3/9 |
| 3 | 局所 | 6.551 | 4.974 | -24.1% | 7/9 |
| 3 | 全文 | 36.208 | 33.637 | -7.1% | 5/9 |
| 4 | 局所 | 6.485 | 5.004 | -22.8% | 7/9 |
| 4 | 全文 | 39.609 | 33.729 | -14.8% | 6/9 |
| 1・2 | 局所 | 6.361 | 4.748 | -25.4% | 14/18 |
| 1・2 | 全文 | 30.921 | 33.403 | +8.0% | 7/18 |
| 3・4 | 局所 | 6.518 | 4.989 | -23.5% | 14/18 |
| 3・4 | 全文 | 38.527 | 33.683 | -12.6% | 11/18 |
| 全系列 | 局所 | 6.457 | 4.854 | -24.8% | 28/36 |
| 全系列 | 全文 | 34.451 | 33.683 | -2.2% | 18/36 |

最初の 2 系列では局所編集の先頭が 2.5%、全文解析の全位置が 8.0% 遅かった。
この差を調べるために両方の順序をもう一度ずつ測った。後半ではそれぞれ 19.1%、12.6% 短縮した。
全系列を通して局所編集全体の中央値は短縮したが、先頭だけを取り出した場合や
全文解析での時間差の向きは安定しなかった。

各系列の前後の `/proc/stat` で、システム全体の非アイドル時間は論理 CPU 15.4–19.5 個分、
CPU 8 と同じ物理コアの CPU 9 の利用率は 92.7–98.2% だった。
この負荷と入力に依存する値であり、絶対時間を負荷の異なる過去の計測と比較しない。

## 命令数とメモリ確保

Callgrind の Ir は百万命令単位。各版 1 プロセス、各位置 3 回、全位置 9 回。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 10.852（10.843–10.892） | 8.532（8.514–8.537） | -21.4% |
| 局所・中央 | 10.651（10.649–10.703） | 8.314（8.314–8.366） | -21.9% |
| 局所・末尾 | 10.116（10.110–10.122） | 7.779（7.717–7.815） | -23.1% |
| 局所・全位置 | 10.651（10.110–10.892） | 8.314（7.717–8.537） | -21.9% |
| 全文・先頭 | 111.342（111.341–111.375） | 111.403（111.380–111.456） | +0.1% |
| 全文・中央 | 108.989（108.917–109.006） | 108.986（108.967–109.033） | 0.0% |
| 全文・末尾 | 106.511（106.504–106.586） | 106.592（106.574–106.603） | +0.1% |
| 全文・全位置 | 108.989（106.504–111.375） | 108.986（106.574–111.456） | 0.0% |

中央に挿入したときの最初の本測定で、呼び出し先込みの命令数を比較した。
`callgrind_annotate --inclusive=yes --threshold=100 --auto=no "$run.cg.8"` による。
各行の区間は重なるため合計できない。

| 処理 | 変更前の Ir | 変更後の Ir | 増減 |
| --- | ---: | ---: | ---: |
| 編集全体 | 10,702,534 | 8,313,534 | -22.3% |
| 見出しの処理と推論 | 3,511,586 | 1,743,976 | -50.3% |
| 通常の推論ループ `solve_with` | 892,648 | 37,818 | -95.8% |
| メモリの確保 | 1,888,916 | 1,363,119 | -27.8% |
| メモリの解放 | 969,092 | 612,105 | -36.8% |
| 局所解析 | 1,651,542 | 1,663,133 | +0.7% |
| 再帰ライブラリ | 1,414,742 | 1,413,481 | -0.1% |
| 公開型の収集 | 668,366 | 668,682 | +0.0% |

変更後は再利用の判定と表の作成が `solve_with` の外に移った。
`Revision::deferred` に 1,203,488 命令、遅延用の表の解放に 653,841 命令を要した。
このため推論ループ単体の減少率は、見出しの処理と推論を合わせた減少率より大きい。

メモリの確保は別の 1 プロセスずつで各位置 3 回。確保・再確保は
`malloc`、`calloc`、`realloc` の合計。要求バイト数は累積値である。

| 条件 | 確保・再確保の回数 | 増減 | 要求バイト数 | 増減 | 解放回数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 局所・先頭 | 8,805 → 6,774 | -23.1% | 1,814,739 → 1,350,344 | -25.6% | 5,645 → 3,615 |
| 局所・中央 | 8,907 → 6,876 | -22.8% | 1,819,172 → 1,354,779 | -25.5% | 5,742 → 3,712 |
| 局所・末尾 | 8,789 → 6,757 | -23.1% | 1,780,785 → 1,316,309 | -26.1% | 5,627 → 3,596 |
| 全文・先頭 | 160,404 → 160,404 | +0.0% | 9,878,021 → 9,878,021 | +0.0% | 156,143 → 156,143 |
| 全文・中央 | 151,690 → 151,690 | +0.0% | 9,434,713 → 9,434,713 | +0.0% | 147,428 → 147,428 |
| 全文・末尾 | 142,996 → 142,996 | +0.0% | 8,992,434 → 8,992,434 | +0.0% | 138,735 → 138,735 |

局所編集で確保・再確保が 2,031–2,032 回減り、要求量は 25.5–26.1% 減った。
全文解析の対照で確保・再確保、解放の回数と要求量が一致した。

利用者が許可した計測枠の拡張を用い、実行順と負荷による変動を確認するために
上限を 12 プロセス、600 秒とした。時間 8、命令数 2、確保回数 2 の計 12 プロセスを実行した。
待機を含む各プロセスの実時間の合計は 249.496 秒。交代する二つを 1 組として
まとめて計り、検査スクリプトを含めた場合は合計 234.590 秒。ビルドと機能検査の時間は除いた。

## 正しさの検査

- [単体テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/edges.rs)
  は公開型の列挙のみで 0 件、同じ関数を二度呼んで 1 件、間接呼び出しを含む例で 3 件の構築を確認した。
  追加分が既存の関数に依存する例と再帰の例では通常の推論経路を維持した。
- [呼び出し先の変更](callers.rs)は 2、9、31 段で公開・非公開の関数を使い分け、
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
- デバッグ版の対象テスト 374 件、リリース版の対象テスト 76 件が成功。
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
