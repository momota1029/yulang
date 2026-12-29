# 関数宣言の入力と推論の処理順を編集間で共有する（2026-12-26）

[前回](../2026-12-26-incremental-edges/README.md)は、関数を一つ追加したときに既存の関数が
参照する相手を引き直す処理を省いた。それでも各関数の引数と本文を読み、依存グラフ全体を
強連結成分に分け直していた。今回は標準プレリュードを使う単一ファイルの `Incremental` で、
この二つの処理を減らす。

## 宣言に残す情報

- [関数の入力](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/declaration.rs)
  は通常の束縛検査の直後、型推論の前に作る。保持するのは Rowan の緑の部分木、名前、
  本文が自分自身を直接読むかどうか、引数と参照トークンの位置である。
  位置は宣言の先頭からのバイト数で、参照は重複と順序を保つ。
  単純な引数と単位引数に対応する。引数と参照はそれぞれ 4 件までとし、深い式で
  根からの探索回数が参照数に比例して増えるのを避けた。上限を超える関数は通常の走査を使う。
- [次の版への対応付け](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/declarations.rs)
  は[局所解析の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/local.rs)
  を通った単純な文書に限る。改行を含む置換範囲を文番号に直し、前後の宣言が同じ緑の部分木を
  指すときだけ入力を共有する。末尾に改行のない文書へ区切りの `()` と宣言を追加するときも、
  直前の文を閉じる改行を除いて行数を数え、構文と挿入位置は通常どおり検査する。
- [宣言の順序と可視性](../../../spec/02-declarations.md)に従い、
  [ファイルの名前表](../../../crates/yu-core/src/effect/nominal/syntax/modules.rs)を
  作り直すときも検査済みの名前を使う。私有名の順序を保ち、その版の文番号でキーを作る。
  現在の木から引数と参照、本文を取得し、コンパイル済みのシンボルを引き直す。
  型、相互再帰の判定結果、構文の親を指すカーソルは宣言の入力に含めない。
  失敗した編集の入力を次の版に公開しない。

## 依存関係と順序

[推論の最初の処理順](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental.rs)
は、字句的な依存グラフと一緒に保存する。グラフ全体を共有できる場合は順序もそのまま共有する。
既存の関数から参照されない新しい関数を一つ挿入した場合は、
[番号の変換](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/order.rs)
で従来と同じ順序を得られる場合に限って、既存の成分を引き継ぐ。

具体的には、関数列の先頭への挿入、または新しい関数からほかの関数への辺がない場合である。
転置グラフの深さ優先探索では、新しい頂点が単独の木になり、旧頂点の終了順は変わらない。
終了順を逆にたどると、先頭の関数番号が挿入位置を下回る最初の成分の直前に、
新しい成分が入る。該当する成分がなければ末尾に入る。それ以外の挿入や、
[メソッド選択で辺が増えた再試行](../../../crates/yu-core/src/effect/nominal/syntax/script/rows.rs)
では通常の分割を使う。型や実行コードを再利用する条件は変えていない。

[Lean の Incremental](../../../lean/Yulang/Incremental.lean) は、今回の Rust における
位置の復元、検査の省略、成分の順序の一致を証明していない。

## 処理量と残る費用

[計測用のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/declarations.rs)
で、1,024 関数の文書に `our extra y = false` と改行を挿入する。
先頭、`f512` の直前、最後の式の後ろを比較する。元の 1,023 関数から `leaf` への辺がある。

| 挿入時の処理 | 従来 | 今回 |
| --- | ---: | ---: |
| 通常の宣言読み取り | 1,025 | 1 |
| 現在の木に対応付けた既存の宣言 | 0 | 1,024 |
| 最初の強連結成分の全体分割 | 1 | 0 |
| 番号変換で引き継いだ成分 | 0 | 1,024 |
| 参照先を引き直した関数 | 1 | 1 |
| 推論し直した成分 | 1 | 1 |

従来の宣言読み取りと全体分割の回数は、対象の入力と処理の呼び出し箇所から求めた。
今回の `read_declarations`、`shared_declarations`、`reused_components` は
計測区間の後で検査する。解析バイト数は順に 34、59、33 である。

初回は保存対象の宣言ごとに名前と固定長の位置情報を割り当て、処理順の配列も保持する。
保存は直近の成功した文書一つ分で、宣言が移動しても古いルートを宣言経由で保持しない。
Rowan のルートの子配列、文番号に依存する名前表、新しい定義と推論状態の構築は残る。
挿入時には既存の辺や成分の番号も変換するため、編集全体には引き続き文書の大きさに比例する処理がある。

## 計測

`31640b3e8f` と同じ版に今回の実装・テスト差分だけを適用したものを比べた。
計測は編集前のコンパイルを終えた直後の `inspect_edit`。局所解析のために初めて索引を
作る費用を含む。両版で局所解析を有効にしたときの編集全体を、ms の中央値（最小–最大）で示す。

| 局所解析あり、スレッド CPU 時間 | 従来 | 今回 |
| --- | ---: | ---: |
| 先頭 | 15.30 (7.28–19.31) | 15.17 (8.33–19.00) |
| 中央 | 16.10 (11.40–17.44) | 14.82 (12.57–20.92) |
| 末尾 | 14.14 (9.05–16.49) | 13.52 (8.21–17.93) |
| 3 か所を合わせた 36 件 | 15.44 (7.28–19.31) | 14.60 (8.21–20.92) |

各位置について系列を合わせた 12 件を集計した。系列 1 は従来版、今回版の順、系列 2 は逆順に
一つずつ実行した。系列 3 と 4 はそれぞれ同じ起動順で、両プロセスを CPU 8 で同時に動かした。
同時実行では相手の実行を待つ時間があるため、経過時間は別々に動かした系列だけを報告する。

| 3 か所を合わせた各 18 件 | 従来 | 今回 |
| --- | ---: | ---: |
| 系列 1–2、局所解析、経過時間 | 12.93 (7.28–18.48) | 14.26 (8.33–32.87) |
| 系列 1–2、局所解析、スレッド CPU 時間 | 12.93 (7.28–18.42) | 14.26 (8.33–20.92) |
| 系列 3–4、局所解析、スレッド CPU 時間 | 16.10 (11.55–19.31) | 15.32 (8.21–19.00) |
| 系列 1–2、全文解析、スレッド CPU 時間 | 21.06 (13.02–39.38) | 26.80 (17.16–32.96) |
| 系列 3–4、全文解析、スレッド CPU 時間 | 29.91 (15.77–36.41) | 34.36 (27.41–43.21) |

系列で差の向きが変わり、局所解析時の待ち時間の短縮は確認できなかった。
対照として局所解析を無効にすると、全文解析後に関数宣言の入力を新しく記録する。
この経路は両方の条件で CPU 時間の中央値が増えた。文書を初めて開く時間や常駐メモリは測っていない。
以上の計時は 8 プロセス、経過時間の単純合計 22.469 秒である。

### 編集区間の命令数

下表は Callgrind が数えた命令数で、単位は百万命令、各 3 件の中央値（最小–最大）。
コンパイラの処理が減ったかを調べるために使い、時間の短縮率はここから推定しない。

| 解析と挿入位置 | 従来 | 今回 | 増減 |
| --- | ---: | ---: | ---: |
| 局所、先頭 | 62.401 (62.383–62.471) | 56.776 (56.526–56.810) | −9.0% |
| 局所、中央 | 60.087 (60.020–60.091) | 54.455 (54.238–54.508) | −9.4% |
| 局所、末尾 | 56.275 (56.233–56.306) | 50.469 (50.459–50.469) | −10.3% |
| 全文、先頭 | 123.002 (122.998–123.017) | 124.605 (124.602–124.835) | +1.3% |
| 全文、中央 | 120.813 (120.809–120.841) | 122.123 (122.100–122.126) | +1.1% |
| 全文、末尾 | 111.621 (111.601–111.634) | 112.869 (112.717–113.068) | +1.1% |

局所解析できた編集では 3 か所とも命令数が減り、全文解析の対照では小幅に増えた。
中央の局所解析の 1 回目を `callgrind_annotate --inclusive=yes --auto=no "$run.cg.8"`
で調べた。呼び出し先を含む `linked_headers` は 1,818 万から 1,382 万命令に減少した。
[再帰関数のコンパイル](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion.rs)
の `recursive_library` は 1,998 万から 2,004 万命令で、今回の編集の 36.8% を占めた。

## 検査と再現

- [宣言の回帰テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/sharing.rs)
  は UTF-8 の引数、重複する読み取り、名前の遮蔽、相互再帰の発生と解消、失敗後の再編集、
  上限を超えた関数と型注釈を扱う。共有された入力の同一性を調べ、構文木、型、VM イメージ、
  実行結果、標準出力、エラー時の診断を一括コンパイルと照合した。
- [依存グラフの回帰テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/edges.rs)
  は辺と処理順を新規のセッションと照合した。3 頂点の全 512 グラフについて、4 か所の
  挿入位置と新しい頂点からの辺の全 16 通りを組み合わせた 32,768 通りも検査した。
  条件を満たす場合は成分内の順序まで通常の分割と一致し、条件外では再利用を見送った。
- 作業用の比較プログラムでも改行境界、置換範囲、追加内容を変えた 684 通りを調べた。
  初回の成功 278 件と診断 406 件のそれぞれに続けてもう一度編集した。成功した合計 962 件で
  型、実行結果、標準出力、ソースを照合し、406 件の診断も一括コンパイルと一致した。
  成功した編集のうち 653 件で宣言の入力を、709 件で成分の順序を引き継いだ。

```sh
export YULANG_CACHE=off CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax --lib -- rows::incremental:: rows::retry:: bindings::parameter_shape:: repl::tests:: recursive::graph::tests:: script::editor::session:: --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_incremental --test cli_repl -- --test-threads=1
cargo test --locked -p yu-core --features syntax --test script_rows -- callback_parents:: annotations:: lexical:: stored_arrows:: --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked

cargo test --locked --release -p yu-core --features syntax --lib -- rows::incremental:: rows::retry:: bindings::parameter_shape:: --test-threads=1
dir=notes/verification/2026-12-26-incremental-edges
prefix=effect::nominal::syntax::script::rows::incremental::edit_tests::declarations
cc -std=c11 -O2 -fPIC -Wall -Wextra -shared "$dir/clocks.c" -o "$run.so" -ldl
timeout 90 taskset -c 8 env LD_PRELOAD="$run.so" "$core" \
  "${prefix}::paired_declaration_parse" --ignored --exact --nocapture --test-threads=1 \
  3>"$run.clocks" >"$run.log" 2>&1
python3 "$dir/match.py" "$run.log" "$run.clocks"
```

`$core` は各版の Cargo が表示したテスト実行ファイル、`$run` は測定ごとの出力先の接頭辞。
[時刻の記録](../2026-12-26-incremental-edges/clocks.c)と
[照合](../2026-12-26-incremental-edges/match.py)は前回と同じである。
[試料](samples.txt)の列は系列、ビルド、挿入位置、回、実行順、局所解析の有無、解析バイト数、
編集全体の ns、構文木の構築までの ns、索引がある場合の構文木の構築までの ns、
同じ 3 区間のスレッド CPU 時間（ns）。未計測値は 0 または `-`。
各位置で 0 回目を予熱、1–3 回目を本測定とし、局所解析の有無による順序を交互に変えた。
環境は Core i7-12700、WSL2 Linux x86_64、rustc 1.100.1、glibc 2.43、CPU 8。

計時のばらつきが大きいため、Valgrind 3.26.0 の Callgrind を追加で使った。
[計数用のフック](instructions.c)は各ビルドの同じテストで、予熱を除く `inspect_edit` の
18 区間だけを計数する。時刻を読む回数と順序がこのテストに固有なので、
[照合用スクリプト](instructions.py)で各区間の経過時間とスレッド CPU 時間の両方を
実際の出力と照合する。計測対象外の処理は含めない。Callgrind 下の経過時間を速度比較に使わない。

```sh
here=notes/verification/2026-12-26-declaration-sharing
cc -std=c11 -O2 -fPIC -Wall -Wextra -shared "$here/instructions.c" -o "$run.so" -ldl
timeout 245 taskset -c 8 env LD_PRELOAD="$run.so" valgrind --tool=callgrind \
  --collect-atstart=no --callgrind-out-file="$run.cg" "$core" \
  "${prefix}::paired_declaration_parse" --ignored --exact --nocapture --test-threads=1 \
  3>"$run.clocks" >"$run.log" 2>&1
python3 "$dir/match.py" "$run.log" "$run.clocks" >"$run.matched"
python3 "$here/instructions.py" "$run"
```

[命令数の試料](instructions.txt)の列はビルド、挿入位置、回、実行順、局所解析の有無、
Callgrind の Ir。実測では Ubuntu の `valgrind` パッケージを作業用に展開し、
`VALGRIND_LIB` とコンパイラの `-I` でその場所を指定した。
命令数の計測は 2 プロセスで計 164.001 秒。ビルドと回帰検査を除く計測全体は
10 プロセスで計 186.470 秒である。

公開用の差分は `4734bb5a60` 上で再検査した。上記の開発用テストは単体 80 件、
CLI の REPL 19 件、差分コンパイル 21 件、指定した型推論の 53 件が通った。
整形、依存グラフ、ワークスペースの型検査も通った。計測用の変更後のリリースビルドでは
指定の単体テスト 63 件が通った。全テストと Lean の検査は実行していない。
