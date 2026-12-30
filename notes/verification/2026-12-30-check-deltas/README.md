# 作用の回数の差分伝播と算術・分岐の検査（2026-12-30）

[設計と証明の範囲](../../design/2026-12-22-inference-cost.md)。
今回の作業単位は、作用の行ごとの静的な出現回数を解く処理と、
型が決まった関数の本体を呼出し時に検査する処理である。

## 回数の計算

[操作別の射影](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/families/count/tests.rs)
では、発生点の一覧を一度だけ作り、各操作について回数が正になった行だけを
結果に反映して消去する。独立した 128 種類の操作をそれぞれ 2 行に流すと、
各種類について結果を調べる行は 256 行から 2 行になった。
3 行に引ける有向辺の全 512 通りで、操作ごとに新たに計算した結果と照合した。

[繰り返しの伝播](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/shots/visits/tests.rs)
では、順に有効になる 96 個の印を一組の操作に対して調べた。
最初からの計算は従来の 96 回から 1 回になり、初回の後は 95 行の回数が
1 から 2 になった。最後の印の位置では回数が 0 のまま変わらない。
辺の選び方 512 通りと加算・選択の 2 通りの組合せでも、毎回解き直す
実装と印が一致した。伝播待ちの組ごとに行数分のビットを保持する。
この結果は作用の回数についての比較で、値の型の上下界を解く処理は対象外である。

## 関数の検査

[入力](branch10.yu) は `f0` に整数の比較と加減算を含む。
各段の定義は直前の関数を二度適用する。ここで従来のスカラー命令の
再利用だけでは入れ子の検査回数が増える。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/apply/dag/tests.rs)
では段数を 3 ずつ増やし、展開する本体数がどう変わるかを調べた。

| 段数 | 呼出し木の節点数 | 計算済みの値から検査 | リテラルから検査 |
| ---: | ---: | ---: | ---: |
| 4 | 31 | 5 | 9 |
| 7 | 255 | 8 | 15 |
| 10 | 2,047 | 11 | 21 |

右の 2 列は、呼出し表に一致せず本体の検査に進んだ回数である。
リテラルから始めると、整数の 3 を受け取る配置と計算結果を読み取る配置の
二つが現れる。型や演算の選択が変わる一般の関数で、この表の増え方は保証しない。
50 段では変更版だけで整数、2 引数、外側にも条件分岐を置く 3 例を検査した。

## CLI での比較手順

開発用ビルドで、検査結果の照合と表の管理の費用を含めても、繰り返しを
減らした効果が見えるかを調べた。Linux x86_64、Intel Core i7-12700、
rustc 1.100.1。比較元は `6085a8473f`。比較元と変更版を別々の場所で
次の設定でビルドし、実行ファイルへの絶対パスを `before` と `after` に入れる。

```sh
unset YUAMI_STANDARD_HEADERS
export CARGO_PROFILE_DEV_DEBUG=0
cargo build --locked -p yu-core --features syntax,pdf --bin yuami
```

[前回の計測用スクリプト](../2026-12-30-pure-call-dag/compare.py) を
一時ディレクトリにコピーし、隣の入力だけを今回の 10 段の例に替える。
別プロセスで `YUAMI_CACHE=off` の `check` を実行し、成功と出力が
空であることを確認する。準備の一組の後、交互に順番を変えた三組を集計した。

```sh
v=notes/verification/2026-12-30-check-deltas
prior=notes/verification/2026-12-30-pure-call-dag
timing="$(mktemp -d)"
cp "$prior/compare.py" "$timing/"
cp "$v/branch10.yu" "$timing/d10.yu"
taskset -c 17 python3 "$timing/compare.py" "$before" "$after"
```

[全記録](paired.tsv) はマイクロ秒単位。準備を含む 8 プロセスの経過時間の
合計は 1.38 秒。並行ビルド中に比較的空いていた論理 CPU 17 に固定した。

| 10 段、単位 ms | 変更前の中央値（最小–最大） | 変更後の中央値（最小–最大） |
| --- | ---: | ---: |
| 経過時間 | 153.810（151.071–176.025） | 131.971（63.188–160.102） |
| 子プロセスの CPU 時間 | 152.797（149.774–174.997） | 130.736（61.711–155.979） |

経過時間の中央値は約 14% 小さかった。ただし範囲は重なり、三組目は逆転した。
この測定で安定した時間短縮は確認できなかった。呼出し表の先で検査する
回数は、既存の命令列の再利用も含めた呼出しの数であり、実行時間と比例しない。
release での速度、作用の処理単独の速度、標準モジュールを使う入力での時間差は未測定。

## 実例と回帰テスト

`check` と `check --types` の 11 入力、計 22 件で終了コードと標準出力、
標準エラー出力が比較元と一致した。これとは別にテストビルドで、
[統計と組版の原稿](../2026-12-30-embedded-headers/report.yu) で 1,769 回、
[PCAtools](../../../examples/bioc/pcatools.yu) で 342 回、
検査中に確定済みのスカラー型を再利用した。いずれも同梱型情報を埋め込まない
ビルドで、同じ関数を繰り返し利用したときもその都度数えた。

```sh
python3 "$prior/equivalence.py" "$before" "$after"
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  apply::dag:: rows::graph::shots:: rows::graph::families:: \
  rows::checkpoint::bundled::image:: scalar_calls:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  --ignored scalar_sharing_in_clients --nocapture --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_order --test script_apply --test script_handlers \
  --test script_handler_state --test script_families --test script_weak \
  --test cli_input -- --test-threads=2
```

この範囲の Rust テストは計 247 件成功した。次の個別ビルドと 22 件の
公理検査も成功した。確認した依存は `propext`、`Classical.choice`、
`Quot.sound` の範囲内である。Rust 実装全体との対応は未証明である。

```sh
cd lean
lake build --wfail Yulang.ScalarCheckDAG Yulang.VisitDeltas
{
  echo 'import Yulang.ScalarCheckDAG'
  echo 'import Yulang.VisitDeltas'
  grep -E '^#print axioms Yulang\.(VisitDeltas|ScalarCheckDAG)\.' Audit.lean
} | lake env lean --trust=0 --stdin
```
