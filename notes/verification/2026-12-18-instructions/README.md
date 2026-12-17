# 上界と命令の検証（2026-12-18）

対象は `6caa14e141` に変更を載せ直した `a28009f64d`（コードは `6331d40547`）。
比較元は `2431c5ebec`。[証明の入口](../../../lean/ASSURANCE.md) に
基準の安全性、計算の同値性、実装の照合を分けて記した。

## 保証とその境界

| 問い | 全入力を量化した結果 | 別に必要な根拠 |
|---|---|---|
| 使用箇所の上界を一つにまとめてよいか | [上界](../../../lean/UPPER.md) の `ground_iff`。構造型の場合の必要十分条件は `assignments_iff` | 任意の構造に対する共通部分の判定は含まない |
| 一般化できない表示の制約をいつ解けるか | `WeakDisplays.order` と `Rust.execute_iff`。同じ要求の取り出し順は結果を変えず、二方向の走査が経路の判断と一致する | 表示の対象の位置、元のグラフは入力。表示以外の辞書全体には未適用 |
| 別名が辞書の効果を隠さないか | [InitializerInputs](../../../lean/Yulang/InitializerInputs.lean) の照合が通れば、未注釈の負の入力から型が供給される間はその根拠を無視してスカラーを固定できない | 各初期値の正しい記録と検査の成功が前提 |
| 推論結果が実行に対応するか | [Reading.verified](../../../lean/Yulang/StructuralSourcePhysical.lean) が同じ制約と宣言から、公開型に適合する引数の全有限実行と命令の観測を結ぶ | 厳格な引数、基本値、分岐、操作要求を持つ断片。検査したイベントから作る命令列に限る |
| 命令処理を変えてよいか | [命令配列](../../../lean/INSTRUCTIONS.md) の復帰位置の登録、受け渡し、実行予算と任意の応答列、打ち切りを含む観測の同値 | Rust への出力と実機の記録を別途検査。通常のスクリプト VM には飛び先と融合の別の証明を使う |

§6 の [核の契約](../../../lean/Yulang/Certified.lean) の四つの前提は維持した。
全ソースからの宣言解決、一般の辞書の決定、任意の Rust の制約伝播と全具体化の一致、
通常の VM での再帰・一般の引数と応答・境界を介した捕捉を結ぶ全体の証明は残る。
今回、これらの一部を扱う証明から全言語の完了と数えた項目はない。

## 実害を伴う反例と検査

- [別名を介した効果の消失](../../../crates/yu-core/tests/script_rows/attached/initializer.rs)。
  整数の辞書は純粋、浮動小数の辞書は `right` を要求する。
  `my w=pick` の後で `w (2.0,1)` を呼ぶと、以前は `[]` と注釈した `read` が
  受理され、外の `right` の腕で 73 を返した。束縛の右辺の負の入力も調べると、
  別名・ラムダ・組・レコードを経由しても同じ注釈を拒否し、行を省けば `[right]` が残る。
- [表示制約の順序](order.tsv)。`.debug` と `.show`、合流後の値とリストそのものの
  表示順を入れ替えた20組。比較元で8組、新版で0組の差があった。
  `python3 order.py <比較元のyulang> <新版のyulang>` で同じ形の表を出せる。
- [命令の融合](../../../lean/Yulang/JumpPair.lean)。検査を通る命令配列で、
  一つ目の値を積んだ後の相対位置が二つ目の読み取りに必要になる例を修正した。
  通常のスクリプトから同じ不一致を起こす例は未確認。
- 辞書の選択を崩すための作業用948入力のうち、新たに64件が実行できた。59件は純粋で99、
  5件は `[ask]` で42。ほかに型が `…` だった1件が `() -> [ask] int` に変わり、
  2件で診断が `Unsupported` から `InconsistentTypes` に変わった。残り881件は差がなかった。
  この探索用集合は固定の回帰集合に含めない。

## 局所の速度

[測定する実行器](../../../crates/yu-core/examples/time_bytecode.rs) に命令列を一度読み込む。
起動、実行、結果検査、解放をまとめて測る。各反復で答えと論理的な命令読み取り回数を検査した。
三つの実行ファイルを同じ CPU に固定して全6順列で測った。
各値は11標本の中央値を取り、さらに6回の中央値を取った時間。単位は ns。

| 入力 | 読み取り | `7ec609243a` | `a58dbd4619` | `f55030919b` | 初めからの短縮 |
|---|---:|---:|---:|---:|---:|
| 分岐 | 8194 | 494593 | 445495 | 329669.5 | 33.35% |
| 構成子 | 4098 | 438530.5 | 427399.5 | 326879 | 25.46% |
| 二度の再開 | 11 | 982 | 978 | 724 | 26.27% |
| 大域の部分適用 | 16385 | 716644.5 | 706929 | 583975 | 18.51% |

[全測定値](costs.tsv) は命令選択と復帰位置の登録方式を比較するためのもの。
スクリプトの型推論や実行全体の改善率には換算できない。表中のコミットは統合後の版を指す。局所測定は統合前の同じ命令モジュールで行った。
先頭の版に限り同じ
`time_bytecode.rs` を置き、対象ごとに別の `CARGO_TARGET_DIR` を指定する。

```sh
cargo build --locked --release -p yu-core --example time_bytecode
taskset -c 10 python3 measure.py "$pre" "$post" "$fast"
```

## 全体の検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` と
  `cargo test --locked -p yu-core --all-features --lib --tests` を実行した。
  テストでは `profile.test.package.yu-syntax.opt-level=1` を指定し、1,934件成功、失敗0、無視12。
  [Playground](../../../web/playground/) の Wasm 11例とブラウザー26例も成功した。
- `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例と出力器23本を実行した。
  Yulang 136,039宣言、SpecExamples 41宣言の公理監査を通過した。
  前回から監査の入口に加えた168定理が使う公理は
  `propext`、`Classical.choice`、`Quot.sound` の範囲内だった。
- [照合のCI](../../../.github/workflows/visibility.yml) の
  `lean/check-{upper,bytecode,higher,jump,source,stored,graph,binary64,outputs,dispatch,visibility}.sh`
  を実行した。上界は115種類、公開型7件、表示制約16件を検査し、改変25件を拒否した。
  初期値を含む関連出力は87件、改変58件。照合の数は同じ入力で重複する記録を除去した結果も含む。
  実行器では19件と高階32件、改変とすり替え104件を検査した。別途、命令の読込み33件、
  通常の VM の命令列8件、分岐の拒否4件、改変8件も検査した。
  推論から出発する検査では15の制約生成記録と30の実行から、改変した命令列10件、
  生成記録9件、観測や回数60件を区別できた。
- [深いコールバック](../2026-12-17-deep-callbacks.py) 534件、
  [境界の交差](../2026-12-17-callback-crossings.py) 220件、
  [値に入れた場合](../2026-12-17-callback-carriers.py) 130件、
  [条件付きの行](../2026-12-17-conditional-rows.py) 144入力2,812呼び出し、
  [再開](../2026-12-18-resumptions/run.py) 592組で期待値との差はなかった。
  [符号付きの行](../2026-12-17-signed-callbacks.py) は599件が行の上界を満たし、
  うち228件で上界が実測より広かった。

## 固定集合

[原文](../../../tools/census/raw_runs.md) と [固定集合](../../../tools/census/runs.md)
は比較元と同じ成否と型、同じ標準出力一致件数だった。runtime での fixture 展開は
Y2 のテストが行った置換だけを含む。

| 原文 | 型検査成功 | 正常実行 | 標準出力一致 | 負例の診断一致 |
|---|---:|---:|---:|---:|
| runtime 128 | 102 | 91 | 72 | 24 / 28 |
| うち fixture あり 27 | 27 | 25 | 22 | 2 / 2 |
| examples 34 | 29 | 29 | 25 | 該当なし |

固定 610 件は成功 312、公開型の欠落 0、失敗 298。
[前の記録](../2026-12-18-outputs/README.md) と同じく、`Unknown` 128、`InconsistentTypes` 57、
`Syntax` 43、`Unsupported` 38、`UnboundRoleRow` 8、`Arity` と `BeforeInitialization` 各 4、
`Unhandled` 3、`UnknownDeriveField`、`AmbiguousImpl`、`NonExhaustiveCase`、
`UnresolvedMethod`、`MissingImpl` 各 2、`Ambiguous`、`UnsatisfiedDerive`、`ModuleLoad` 各 1。

[推論と実行の計測](../../../tools/census/inference_time/) は、並行するビルドの影響があるため
他のビルドが落ち着いた時点に CPU 10 に固定した条件でも繰り返した。`301c0cfdf` と今回で型が得られた193入力の合計は
基準 77.204 ms、今回 72.238 ms。他のビルドと並行した測定では 87.304 / 80.123 ms だった。
この差から推論器全体の高速化は主張しない。
CPU を固定した測定で、今回成功した312件の推論合計は 235.227 ms。
対応する Y2 の記録があり正常実行した264件では推論 209.836 ms、実行 100.834 ms。
[保存された Y2 の値](../2026-12-15-check-types-census/dictionary-products/outcomes.csv) は
`build_poly` 74,224.4 ms、`execute` 14,757.864 ms。異なる工程・環境での参考値である。
