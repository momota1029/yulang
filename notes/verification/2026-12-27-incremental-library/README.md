# 新しい単項関数を挿入したときの再帰関数の差分処理（2026-12-27）

[前回の計測](../2026-12-27-file-table/README.md)で、1,024 関数の中央に 1 関数を挿入した際に
`Prelude::recursive_library` が編集全体の約 31% の命令を使った。既存の中間コードを再利用しても、
見出しから候補を集め直し、呼び出しグラフを分割して、再帰関数とその依存先を求めていた。

## どの結果を引き継げるか

[局所解析](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/local.rs)が
平坦な文書と挿入位置の両側を検査し、新しい名前が旧文書の識別子に一度も現れないと確認した場合を扱う。
引数名や既定の環境から読み出す名前もこの検査に含む。旧関数から新関数への辺は存在しない。
したがって旧関数同士の強連結成分は変わらず、新たな閉路は新関数の自己呼び出しに限られる。

- [保存時](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects.rs)に、
  すべての束縛が保存可能な関数で、一つの束縛に一つの中間コードが対応するときだけ、
  再帰関数から到達できる関数の印を残す。置換などで再分割したときは、不要になった印も消える。
- [挿入時](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)は
  式や REPL の区切り `()` を文として数え、関数の番号からは除く。旧関数の見出しと本体を
  保存済みのグリーンノードと照合し、位置は新しい構文木から取る。型注釈、同名の束縛、
  持ち上げた case、保存できない呼び出しなど、条件を満たさない場合は通常の処理に戻る。
- 新関数だけを中間コードに変換する。保存した呼び出し先は、順序と重複を保ち、
  挿入位置以降の番号を一つずらす。新関数が自己再帰する場合に限り、印のない依存先をたどる。
  既存の再帰関数を呼ぶだけの関数には印を付けない。次の版の表はこの処理が完了してから渡す。
- [通常の経路](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion.rs)でも、
  関数名の文字列と、中間コード生成時とリンク時の名前表を共有する。通常の分割で利用できないと
  分かった関数はリンク前に表から除く。実行先の割り当てと未使用定義の検査はこれまでと同じ順序で行う。
  検査済みの位置の集合には宣言数分の容量を確保し、`FxHashSet` を使う。

関数数を V、保存した呼び出しの数を E とすると、番号の更新、照合、名前表の作成に
平均 O(V + E) の処理が残る（名前の長さを固定し、新規の本体の解析を除く）。
既存の関数の数にかかわらず一定時間で済む処理ではない。
[Lean の Incremental.Code.image_exact](../../../lean/Yulang/Incremental.lean) の前提と
計算規則は変えていない。Rust の挿入判定と呼び出し先の付け替えがその前提を満たすことは未証明である。

## 比較条件

変更前は `f5ab37561a`、変更後は同じ版に今回の実装と回帰テストを加えた版。
ビルド先と worktree を分け、両版で
[paired_declaration_parse](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
をリリース設定で実行した。1,024 関数と末尾の式 `say (f1022 0)` を持つ文書に対して、
先頭、`f512` の直前、末尾にそれぞれ `our extra y = false` と改行を挿入する。
計測区間は成功版からの `inspect_edit`。局所解析の対象は順に 34、59、33 バイト。
対照の「全文」では局所解析を無効にし、20,421 バイトを解析した後、通常の差分推論を行う。

計測区間の外で一括コンパイルと型、VM イメージ、実行結果、出力を比較した。
局所解析では 1,024 件の宣言、名前、推論成分を引き継ぎ、既存の中間コード 1,024 件の
番号を更新し、新規に 1 件を生成した。変更後の局所解析ではすべての試行で
ライブラリの差分処理を通ったことも検査した。

## 編集時間

単位は ms。中央値（最小–最大）を示す。位置ごとに予熱 1 回と本測定 3 回を行い、
局所・全文の順を毎回入れ替えた。最初の系列では全文の経過時間の差が 3.2% と小さく、
末尾のばらつきも大きかったため、両版の実行順を逆にしてもう 1 系列測定した。
各位置は 6 回、全位置は 18 回の中央値。増減は丸める前の中央値から求めた。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 2.394（2.230–2.835） | 1.744（1.553–2.169） | -27.2% |
| 局所・中央 | 2.288（2.179–2.510） | 1.706（1.577–1.779） | -25.4% |
| 局所・末尾 | 2.229（1.968–2.800） | 1.648（1.530–1.935） | -26.1% |
| 局所・全位置 | 2.332（1.968–2.835） | 1.726（1.530–2.169） | -26.0% |
| 全文・先頭 | 9.399（9.145–11.705） | 8.990（8.849–9.282） | -4.3% |
| 全文・中央 | 9.243（8.853–9.938） | 8.789（8.378–9.203） | -4.9% |
| 全文・末尾 | 8.468（8.164–10.183） | 8.161（7.632–10.032） | -3.6% |
| 全文・全位置 | 9.220（8.164–11.705） | 8.880（7.632–10.032） | -3.7% |

系列・位置・回をそろえると局所は 18 組すべてで、全文は 18 組中 16 組で短縮した。
局所の全位置のスレッド CPU 時間は 2.332（1.968–2.834）ms から
1.726（1.530–2.148）ms に減った。全文は試料の範囲が広く重なり、差は小さい。
この文書は単純な同型の関数が続く。相互再帰を多く含む文書、初回コンパイル、
実行時の処理速度への効果は測っていない。

## 命令数と処理の内訳

Callgrind の Ir を百万命令単位で示す。各位置 3 回、全位置 9 回の中央値（最小–最大）。

| 条件 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所・先頭 | 22.434（22.407–22.457） | 16.196（16.165–16.224） | -27.8% |
| 局所・中央 | 21.979（21.978–21.992） | 15.972（15.929–16.011） | -27.3% |
| 局所・末尾 | 20.846（20.828–20.848） | 15.107（15.104–15.108） | -27.5% |
| 局所・全位置 | 21.979（20.828–22.457） | 15.972（15.104–16.224） | -27.3% |
| 全文・先頭 | 115.785（115.758–115.791） | 112.653（112.623–112.688） | -2.7% |
| 全文・中央 | 113.661（113.631–113.686） | 110.326（110.305–110.332） | -2.9% |
| 全文・末尾 | 105.514（105.493–105.528） | 101.814（101.801–101.853） | -3.5% |
| 全文・全位置 | 113.661（105.493–115.791） | 110.326（101.801–112.688） | -2.9% |

中央の局所編集の本測定 1 回目（第 8 区間）を
`callgrind_annotate --inclusive=yes --threshold=100 --auto=no` で調べた。
各行は呼び出し先の命令を含み、インライン展開によって内訳が変わる。行同士は加算できない。

| 処理 | 変更前の Ir | 変更後の Ir |
| --- | ---: | ---: |
| 編集全体 | 21,979,213 | 15,928,821 |
| 関数ライブラリの構築 `Prelude::recursive_library` | 6,894,607 | 1,800,676 |
| 未検査の定義を拾う処理 `Library::complete` | 978,719 | 203,315 |
| 見出しの処理と推論 `Driver::linked_headers` | 5,608,462 | 5,895,906 |
| うち束縛の準備 `Revision::binding` | 1,894,497 | 2,019,833 |
| 局所解析 `Snapshot::declaration` | 3,324,819 | 3,299,109 |

この区間でライブラリの構築は 73.9%、未検査の定義を拾う処理は 79.2% 減った。
一方で見出しの処理と推論は 5.1% 増え、変更後の全体の 37.0% を占めた。
次はこの中で、既存の束縛を復元するコストと、推論に必要な表を作るコストを切り分けたい。

## メモリ確保

テストスレッドの `malloc`、`calloc`、`realloc` 呼び出しの合計。
各条件で本測定 3 回の値は一致した。要求量には再確保のたびに要求した全バイトを含む。
アラインメント指定などの別の API、ピーク使用量や常駐量は計測対象外とした。

| 条件 | 確保・再確保の回数 | 増減 | 要求バイト数 | 増減 | 解放回数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 局所・先頭 | 21,195 → 14,983 | -29.3% | 3,412,579 → 2,215,114 | -35.1% | 16,963 → 10,777 |
| 局所・中央 | 21,297 → 15,085 | -29.2% | 3,417,014 → 2,219,549 | -35.0% | 17,060 → 10,874 |
| 局所・末尾 | 20,155 → 13,943 | -30.8% | 3,323,263 → 2,125,798 | -36.0% | 15,921 → 9,735 |
| 全文・先頭 | 163,496 → 161,428 | -1.3% | 10,215,697 → 9,895,400 | -3.1% | 159,235 → 157,167 |
| 全文・中央 | 155,808 → 152,714 | -2.0% | 9,786,645 → 9,452,094 | -3.4% | 151,546 → 148,452 |
| 全文・末尾 | 147,112 → 142,996 | -2.8% | 9,268,585 → 8,919,703 | -3.8% | 118,280 → 114,164 |

計測は時間 4、命令数 2、確保回数 2 の計 8 プロセス、合計 66.110 秒。
ビルドと機能検査の時間は含めていない。命令数と確保回数を計測した実行は時間の比較から除いた。

## 検査

[ライブラリ単体](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)で、
相互再帰への呼び出し、自己再帰の追加と除去、ライブラリで扱えない関数とその呼び出し元を検査した。
毎回、一括構築したものと到達可能な関数、名前表、リンク後の実行先と位置を比較した。
[編集のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/code_tests/insertion.rs)
では途中の失敗、REPL の区切り、候補から除外される束縛を含む版で経路を確認した。

[照合プログラム](closure.rs)では、3 関数の各本体を定数か 3 関数のいずれかへの呼び出しとした。
全 64 通りで 2 個の出力文を交ぜ、6 か所それぞれに自己再帰関数を挿入し、続いてその呼び出し元を挿入した。
計 768 回の編集で一括コンパイルと型が一致した。深さ 0、1、2、5、64 での実行は
エラー 2,844 回を含めて延べ 3,840 回。実行結果と標準出力が一致した。

前回と同じ作業用プログラムでも一括コンパイルと照合した。

- 同一の文書で失敗後に同名の定義を追加する操作を 110 回繰り返し、失敗時の診断と保存したソース、
  成功時の型・実行結果・出力が一致した。
- 改行境界付近の編集 684 系列で成功 962 回、診断 406 回が一致した。
- 再帰を含む連続挿入 126 系列で深さを変え、3,780 回の実行結果と出力が一致した。
- 引数や名前の位置を調べる 14 系列で成功 84 回、診断 14 回が一致した。

デバッグ版の対象テスト 289 件、計測用のリリース版 71 件が成功した。
公開版は並行して進んだ main（`000e00caf4`）に同じ実装差分を載せたもの。
`git diff` で計測用の差分と一致することを確認し、デバッグ版のテストと照合プログラム、
書式、依存グラフ、ワークスペースの検査を再実行した。計測とリリース版のテストは比較用の版だけで行った。
両版とも `typeset/tex_symbols.rs` の `letter` に既存の未使用警告が出た。
全テストと Lean のビルドは実行していない。

## 再現

WSL2 Linux x86_64、Core i7-12700、rustc 1.100.1、glibc 2.43、Valgrind 3.26.0。
計測時は CPU 8 に固定し、[時間と命令数](../2026-12-27-library-reuse/README.md#検査と再現)、
[メモリ確保](../2026-12-27-file-table/README.md#再現)の手順を使った。
機能検査時のコマンドは次のとおり。照合プログラムでは、今回のビルドで作成した
`yu-core` の rlib を一つだけ含む専用の `CARGO_TARGET_DIR` を使用した。

```bash
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/dev"
export YULANG_CACHE=off CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
timeout 1400 cargo test --locked -p yu-core --features syntax --lib -- 'rows::incremental::' 'rows::retry::' 'branch::recursion::objects::' 'bindings::parameter_shape::' 'repl::tests::' 'recursive::graph::tests::' 'script::editor::session::' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_incremental --test cli_repl --test scalar_syntax --test recursive_case --test script_reexports --test script_aliases -- --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_rows -- 'callback_parents::' 'annotations::' 'lexical::' 'stored_arrows::' 'symbols::' 'higher_kind' --test-threads=1
timeout 1000 cargo test --locked -p yu-core --features syntax --test script_modules -- 'lexical_parents_and_qualified_exports_are_distinct' 'linked_curried_scalar_results_are_checked_after_shadowing' 'private_product_bindings' 'a_module_function_reads_both_fields' 'flat_scalar_range_alias' 'qualified' 'reexport' 'band::' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_order --test script_poly -- 'forward_' 'unused_' 'recursive_' 'earlier_' 'roots_dependencies' 'initializers' 'shadow' 'constructor' --test-threads=1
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
```

- [時間](samples.txt)は系列、版、位置、回、順番、局所解析の有無、解析バイト数、編集・構文木構築・
  索引構築済みの構文木構築の各経過時間、同じ 3 区間のスレッド CPU 時間の順。単位は ns。
  回が 0 の行は予熱。対照で計測しない欄は 0 または `-`。
- [命令数](instructions.txt)は版、位置、回、順番、局所解析の有無、Ir の順。
- [確保回数](allocations.txt)は同じ先頭 5 列に続けて、`malloc`、`calloc`、`realloc`、
  非 null の `free` の各回数、要求したバイト数を記録した。
