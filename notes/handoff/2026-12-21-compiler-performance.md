# Yulang のコンパイル高速化の引き継ぎ（2026-12-21）

組版、通常のコード、統計コードで、型推論からバイトコード生成までの待ち時間を短くする。
次は **組版の初回コンパイルが遅くなる条件の切り分け** を優先する。
統計例22では **関数と分岐の展開** が最も大きい。

作業の起点は最新の `origin/main`。引き継ぎ時の元の作業ディレクトリには
別件の未公開コミットと未コミットの変更がある。そこでローカルの `main` を
上書きせず、[作業規則](../../AGENTS.md)に従って別の worktree とビルド先を使う。
`work/compiler-five` の差分は公開用に載せ直したので、再度取り込む必要はない。

## 最初に見る記録

- [関数・演算子・文字列・型の形・命令列の変更](../verification/2026-12-21-compiler-five/README.md)
  が前半。後半の比較の基準はこの変更を含む。
- [固定引数、レコード、組み込み関数、型推論の変更と再現手順](../verification/2026-12-21-repeat-calls/README.md)
  と [6組の実測値](../verification/2026-12-21-repeat-calls/paired.tsv) が後半。
  `b` は変更前、`t` は変更後。奇数組は変更前が先、偶数組は変更後が先。
  `compile_ns` は `run_entry` の開始から実行コールバックに入るまで。
  標準ライブラリの初期化、入力本体の読み込み、VM実行、PDF出力は区間外。

以下は後半の結果。時間の変化率は各組で計算した比率の中央値。残りの列は
変更後のコンパイル時間に占める割合の中央値で、構文処理や最終検査などを省いている。

| 入力 | 時間の変化率 | 型・効果推論 | 関数と分岐の展開 | 命令生成・求解・リンクなど |
| --- | ---: | ---: | ---: | ---: |
| [組版](../../examples/yumark_article/main.yu) | +38.7% | 27.3% | 30.3% | 24.8% |
| 通常14本の合計 | +1.2% | 36.6% | 9.8% | 3.9% |
| [統計例21](../../examples/21_streaming_fit.yu) | +0.1% | 42.1% | 30.6% | 6.5% |
| [統計例22](../../examples/22_variable_fit.yu) | −0.8% | 8.6% | 65.4% | 13.3% |

固定引数の反復は−47.0%、4項目のレコード生成は−8.9%で、いずれも6組すべてで短縮した。
毎回違う定数は+4.2%。[固定引数の処理](../../crates/yu-core/src/effect/nominal/syntax/script/scalar_calls.rs)
では最初の組み合わせを1通りだけ覚え、同じ組み合わせの2回目で共有を試み、3回目から再利用する。
組版ではこの再利用が0回だった。定数ごとに記録を増やす案は、保持量と照合の負担も調べる。

## 次に調べること

1. 組版は変更前が先の3組で−14.5%、変更後が先の3組で+86.3%だった。
   [同じ記事を2巡した検査](../verification/2026-12-21-repeat-calls/warm.sh)でも
   +30.7%から−11.5%へ逆転した。まず同一版を両側に置いた対照で、初回と2巡目を分ける。
   [命令生成](../../crates/yu-core/src/recursive/branch/compile.rs)の `emit` と
   `closed` の所要時間、確保量、ページフォールトを照合する。原因は未確定。
2. 統計例22は [apply.rs の finish](../../crates/yu-core/src/effect/nominal/syntax/script/apply.rs)、
   [control.rs の conditional と case](../../crates/yu-core/src/effect/nominal/syntax/script/control.rs)
   の順に見る。計測した中央値はそれぞれ22.69、15.71、8.88 ms。
   同じ関数本体や分岐で反復する作業を数え、引数の評価順、捕捉、数値の選択、効果、深さの検査を保つ。
3. 通常コードと統計例21では [推論の計測箇所](../verification/2026-12-21-compiler-phases/instrument.py)
   の `Source` と `Shapes` を分けて調べる。型表示、エラー位置、返り値、出力、組版PDFを比較する。

[計測規則](../../rules/performance.md)の通常枠は8プロセス、10分以内。
前回の後半は通常8プロセスと承認済みの追加8プロセスを使い切った。
上記の再現手順を一括実行すると通常枠を超える。まず保存済みの実測値を使う。

## 検証の範囲

計測時は26入力の型表示、エラー10件、実行7件、組版PDFを照合した。
既知の失敗は `yumark_chapters` の `table_columns_report_shape_errors_before_indexing_cells`。
`[[]]` に対して実行時の `empty table column` を期待するが、変更前後とも
`128..148: Branch(Inconsistent)` が型検査で出る。期待値は変更していない。

公開時は `1bfe6b1c7d` の上に変更を載せ直し、計測した4版のソースを公開履歴から
復元できることを Git のツリーで照合した。以下の検査を再実行し、単体19件、統合927件が成功した。
公開時に性能計測、全統合テスト、Lean のビルドと公理監査は再実行していない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=4
cargo test --locked -p yu-core --features syntax,pdf --lib scalar_calls -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_choice --test script_text \
  --test script_order --test script_rows -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j4
cargo check --locked -p yu-playground --target wasm32-unknown-unknown -j4
```
