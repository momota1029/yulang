# 関数の挿入後も既存の中間コードを共有する（2026-12-27）

[前回の測定](../2026-12-26-declaration-sharing/README.md)では、1,024 関数の中央に
宣言を一つ足すとき、`recursive_library` が編集全体の命令数の 36.8% を占めた。
名前の並びが変わると既存の呼び出し先の番号が使えなくなり、関数本体の中間コードを
すべて作り直していた。今回は標準プレリュードを使う単一文書の `Incremental` で、
本文と、その版での呼び出し先を別々に保持する。

## 共有の条件

1. [局所解析](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/local.rs)
   が、単純な文書への束縛一つの挿入と、旧文書内の全識別子にその名前がないことを確認する。
   [宣言と可視性](../../../spec/02-declarations.md)の規則により、旧文書の呼び出し先が新しい
   宣言に変わることはない。プレリュード名の遮蔽や未確認の全文解析にこの条件を適用しない。
2. [再帰関数のコンパイル](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion.rs)
   が今回の候補を選ぶ。式、初期化する値、同じ名前の私有関数、引数が複数ある関数などのため、
   文番号、束縛の通し番号、候補の番号は異なる。以前の見出しを探す位置は照合の手がかりであり、
   見出しが一致しなければ現在の構文を読む。
3. [保存した中間コード](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects.rs)
   を新しい番号で使う前に、選択後の名前列が一つの挿入を除いて一致することを検査する。
   名前列が等しい場合には従来の再利用条件を使う。いずれの場合も引数の情報と右辺の構文木を
   照合する。型別名がある文書や独立した番号を使う入れ子の case などへの制限は変えていない。
4. 挿入位置を `k` とすると、以前の番号 `i` を `i < k` ではそのまま、それ以外では
   `i + 1` とする。関数自身の位置と、前回成功した版の各呼び出し先の両方にこの写像を適用する。
   呼び出し先を並べた列は、同じ相手への重複を含めて `calls` の走査順を保つ。
   依存グラフはこの列から作り、利用可能な関数と再帰する関数からの到達範囲を計算し直す。
5. リンク時に実際に使う関数のコピーを作り、同じ `calls` で現在の列から実行時のアドレスを埋める。
   共有する本文に残った過去の番号は使わない。再帰で戻ってくる辺のため、呼び出し先を
   たどる前にアドレスを割り当てる。失敗した編集の番号や途中のアドレスは引き継がない。

呼び出し先 2 件までは列の中に直接持ち、それを超えると別途領域を確保する。
本文を共有する一方、列のコピーとグラフの構築は残る。候補数と呼び出しの総数に比例する
処理があり、文書の大きさによらず一定時間で編集できるわけではない。

[閉じた再帰関数の呼び出し深さ](../../design/2026-12-18-scalar-depth.md)は変わらない。
[Lean の Code.image_exact](../../../lean/Yulang/Incremental.lean) は保存した入力の正しさを
前提に現在の版でリンクする。Rust の番号の対応付けと呼び出しの復元はこの定理の前提に関わる。
今回の実装がその前提を満たすことを Lean で証明したわけではない。

## 計測

`fbefe325d2` と同じ版に今回の実装とテストの差分を適用したものを比較した。
[既存のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
で 1,024 関数の文書に `our extra y = false` と改行を挿入する。
位置は先頭、`f512` の直前、最後の式の後ろ。元の 1,023 関数が `leaf` を参照する。
編集前のコンパイルは計測区間の外とし、索引の初回構築を含む `inspect_edit` を測った。
各サンプルで型、VM イメージ、実行結果、標準出力を一括コンパイルと照合した。

局所解析した場合、新しく作る中間コードは 1,025 件から 1 件に減った。
以前は候補の名前列が変わると全件を生成していた。今回は測定区間の後で
`generated_objects = 1` と `reindexed_objects = 1024` を検査した。
後者は新しい番号体系で使えるようにした既存の件数で、末尾に挿入して番号の値が
変わらない場合も含む。従来の `reused_objects` は名前列が等しい場合の件数である。
既存の宣言の入力と最初の強連結成分は両版とも 1,024 件を再利用した。

### 編集全体の命令数

Callgrind で計数した百万命令単位の中央値（最小–最大）。各位置 3 件。
全文解析の対照では局所解析だけを無効にし、通常の差分推論を使う。

| 解析と挿入位置 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 局所、先頭 | 56.798 (56.638–56.908) | 40.461 (40.336–40.532) | −28.8% |
| 局所、中央 | 54.150 (54.141–54.199) | 40.209 (40.133–40.288) | −25.7% |
| 局所、末尾 | 50.438 (50.370–50.493) | 38.505 (38.409–38.536) | −23.7% |
| 全文、先頭 | 124.643 (124.354–124.831) | 123.944 (123.514–123.992) | −0.6% |
| 全文、中央 | 122.094 (122.087–122.206) | 121.366 (121.219–121.371) | −0.6% |
| 全文、末尾 | 112.925 (112.919–112.940) | 112.087 (112.075–112.088) | −0.7% |

中央の局所解析の 1 回目を `callgrind_annotate --inclusive=yes --auto=no "$run.cg.8"`
で調べた。`recursive_library` は呼び出し先を含めて 20,135,517 命令から
6,790,902 命令に減った（−66.3%）。編集全体に占める割合は 37.2% から 16.9% になった。
変更後の同じ区間では `linked_headers` が 14,082,661 命令（35.1%）を占め、
うち 6,116,264 命令が現在の木に宣言を対応付ける `Declaration::open` にかかった。

### 編集全体の時間

Callgrind を使わず、変更前、変更後の順で 1 本ずつ計測した。最初の系列で
全文解析の対照にも大きな差が出たため、順序を逆にした系列も測った。
両系列で局所解析が速くなった一方、短縮率は実行順や同時に動く処理の影響を受けうる。
単位は ms の中央値（最小–最大）。各位置は両系列を合わせて 6 件、全位置は 18 件。

| 局所解析、経過時間 | 変更前 | 変更後 | 増減 |
| --- | ---: | ---: | ---: |
| 先頭 | 9.601 (7.161–14.507) | 8.333 (5.607–11.755) | −13.2% |
| 中央 | 11.714 (8.219–12.208) | 8.951 (5.138–10.992) | −23.6% |
| 末尾 | 10.893 (9.726–14.832) | 8.214 (5.223–11.696) | −24.6% |
| 全位置 | 10.893 (7.161–14.832) | 8.951 (5.138–11.755) | −17.8% |

| 全位置での比較 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 局所、系列 1 の経過時間 | 9.450 (7.161–12.331) | 5.800 (5.138–10.101) |
| 局所、系列 2 の経過時間 | 11.778 (10.274–14.832) | 10.856 (8.087–11.755) |
| 局所、両系列のスレッド CPU 時間 | 10.883 (7.160–14.831) | 8.950 (5.138–11.754) |
| 全文、両系列の経過時間 | 23.177 (14.248–40.191) | 19.868 (16.028–33.369) |
| 全文、両系列のスレッド CPU 時間 | 22.976 (14.249–40.189) | 19.868 (15.519–33.367) |

局所解析での短縮率は系列 1 で 38.6%、系列 2 で 7.8% だった。
全文解析では命令数の変化が小さいので、経過時間の差をそのまま実装の効果とはみなせない。
初回コンパイル、アプリケーションの実行速度、ピークメモリは測っていない。

## 検査と再現

- [中間コードのテスト](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects.rs)
  では、相互再帰の途中と先頭に宣言を追加した。二つの相手への重複を含む呼び出し列と本文の
  共有を調べ、宣言の後ろ側から実行用にリンクしたときのアドレスまで検査した。
- [編集の回帰テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/code_tests/insertion.rs)
  では、失敗と再編集、再帰関数から新たに到達できる関数、後続の整数編集、REPL の区切り、
  私有名の重複、複数引数、プレリュードの遮蔽、全文解析への移行を扱った。
  成功例では型、シリアライズした VM イメージ、複数の深さでの実行結果と出力を比較した。
- 作業用プログラムで改行の前後を編集してからさらに関数を追加する 684 通りを調べた。
  962 回の成功について型、実行結果、標準出力とソースが一致し、406 回の失敗について診断が
  一致した。成功中 586 回で `reindexed_objects` が正になった。
- 別の作業用プログラムで 3 種類の呼び出し先、6 か所の挿入位置、続く 7 か所の挿入位置を
  組み合わせた。各系列で再帰する関数、通常の関数、さらに別の再帰する関数を挿入した。
  各編集後、深さ 0–8 と 256 の計 3,780 回で一括コンパイルと実行結果および標準出力が一致した。

```sh
export YULANG_CACHE=off CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- rows::incremental:: rows::retry:: branch::recursion::objects:: bindings::parameter_shape:: repl::tests:: recursive::graph::tests:: script::editor::session:: --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_incremental --test cli_repl --test scalar_syntax --test recursive_case -- --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_rows -- callback_parents:: annotations:: lexical:: stored_arrows:: --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked --release -p yu-core --features syntax --lib -- rows::incremental:: rows::retry:: bindings::parameter_shape:: branch::recursion::objects:: --test-threads=1
```

計測用のリリースビルドと公開前の検査は別の worktree で行った。
各版の実行ファイルを `$core`、各プロセスで別々に指定する出力先の接頭辞を `$run` とする。
[時計の記録と照合](../2026-12-26-incremental-edges/README.md)、
[命令数の抽出](../2026-12-26-declaration-sharing/README.md)には前回の道具を使った。

```sh
dir=notes/verification/2026-12-26-incremental-edges
here=notes/verification/2026-12-26-declaration-sharing
prefix=effect::nominal::syntax::script::rows::incremental::edit_tests::declarations
cc -std=c11 -O2 -fPIC -Wall -Wextra -shared "$dir/clocks.c" -o "$run.so" -ldl
timeout 90 taskset -c 8 env LD_PRELOAD="$run.so" "$core" \
  "${prefix}::paired_declaration_parse" --ignored --exact --nocapture --test-threads=1 \
  3>"$run.clocks" >"$run.log" 2>&1
python3 "$dir/match.py" "$run.log" "$run.clocks"

# 命令数の計測時は別の出力先を使う。
cc -std=c11 -O2 -fPIC -Wall -Wextra -shared "$here/instructions.c" -o "$run.so" -ldl
timeout 245 taskset -c 8 env LD_PRELOAD="$run.so" valgrind --tool=callgrind \
  --collect-atstart=no --callgrind-out-file="$run.cg" "$core" \
  "${prefix}::paired_declaration_parse" --ignored --exact --nocapture --test-threads=1 \
  3>"$run.clocks" >"$run.log" 2>&1
python3 "$dir/match.py" "$run.log" "$run.clocks" >"$run.matched"
python3 "$here/instructions.py" "$run"
```

[時間の試料](samples.txt)の列は系列、ビルド、位置、回、実行順、局所解析の有無、解析バイト数、
編集全体の ns、構文木を作るまでの ns、索引があるときの構文木を作るまでの ns、
同じ 3 区間のスレッド CPU 時間（ns）。未計測値は 0 または `-`。
[命令数の試料](instructions.txt)はビルド、位置、回、実行順、局所解析の有無、Callgrind の Ir。
各位置で 0 回目を予熱、1–3 回目を本測定とし、局所解析と全文解析の順序を交互に変えた。
環境は Core i7-12700、WSL2 Linux x86_64、rustc 1.100.1、glibc 2.43、CPU 8。
Valgrind 3.26.0 は作業用ディレクトリに展開し、`VALGRIND_LIB` と `-I` でその場所を指定した。
計時は 4 プロセスで 5.706 秒、命令数の計測は 2 プロセスで 102.338 秒。
ビルドと回帰検査を除く合計は 6 プロセスで 108.044 秒である。

`8f410be084` に載せ直した差分で単体 84 件、CLI の REPL 19 件、再帰する case 12 件、
スカラー構文 6 件、差分コンパイル 23 件、指定した型推論 53 件が通った。
整形、依存グラフ、ワークスペースの検査も通った。計測用の変更後のリリースビルドでは
指定した単体テスト 67 件が通った。全テストと Lean の検査は実行していない。
