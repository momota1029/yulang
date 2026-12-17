# 共有した位置の探索と通常の VM の検証

2026-12-18。対象は `2071ce449c`、比較元は `e9d091e089`。
全体の入口は [保証の読み方](../../../lean/ASSURANCE.md) に置く。

## 三つの主張を区別する

| 問題 | 基準の判断 | 等価性・仕事量 | Rust と比べる部分 |
|---|---|---|---|
| 弱い表示の制約 | [積を含む符号付きの経路](../../../lean/Yulang/Exposure.lean) | [equivalent](../../../lean/Yulang/ExposureExecution.lean) と [linear](../../../lean/Yulang/ExposureCost.lean) | [要求の混在順から判定まで](../../../lean/Yulang/ExposureReplay.lean) |
| 弱い辞書の決定 | [供給のある入力への経路](../../../lean/Yulang/WeakKeys.lean) | 同ファイルの `pin_iff`、`decision`、`stable`、`Late.both` | [辞書の鍵の決定](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/weak_keys.rs) と決定後の行の検査 |
| 通常のスカラー命令 | [許された入力と結果](../../../lean/Yulang/JumpContract.lean) | [元命令と融合後の両方向](../../../lean/Yulang/JumpExecution.lean)、[初期化からの全経路](../../../lean/Yulang/JumpControl.lean) | [実行位置とセル](../../../lean/Yulang/JumpScriptReplay.lean) |
| ハンドラの探索と再開 | [境界を通過した各座標](../../../lean/Yulang/WindowByteSparse.lean) | [命令列の安全性](../../../lean/Yulang/WindowByteRouteSound.lean)、[通常のマスクで足りる条件](../../../lean/Yulang/WindowScriptSparse.lean) | [通常 VM の切り出しと復帰](../../../lean/Yulang/WindowScriptRestore.lean) |

§6 の量化子と前提は維持した。今回消えた前提は各段階に局所的なものである。
表示の制約に必要な位置は元の辺と要求から求め、通常のスカラー命令では
実行中の読み出しの妥当性を初期状態から導いた。対象となる命令列の検査成功は必要である。
全構文から検査に使う情報を過不足なく作る証明、一般の role の解と公開型の全具体化の対応、
送出前の全履歴の生成、外部入出力とレジスタ内の全ての値についての対応は残る。

## 順番を入れ替えた反例

```yulang
use std::list::*
my id x = x
my render (x:list _) = (x.debug, (if true: x[0] else: 1).debug)
our p = id render
```

`1` は合流した結果の下限を与える。これだけでは `x` の要素型を決められない。
[回帰](../../../crates/yu-core/tests/script_rows/console.rs) では左右どちらの順序でも
未使用なら曖昧な辞書を診断し、`p [2]` を足せば要素が `int` と決まる。
`bool`、`str`、合流先だけが `float` になる場合も調べた。
[タプルの回帰](../../../crates/yu-core/tests/script_rows/products/positions.rs)
では、分解と射影で同じ辞書の要求を追跡する。
効果のある辞書を後から選んだ場合は、元の行と遅れて届いた行の両方を検査する。

## 探索単体の測定

`n` 個の点を鎖につなぎ、両方の表示を要求する。`shared` は遠端にある同じ積に
全点から制約をたどる。`single` は起点を手前の一つに減らす。`empty` は積の制約を外す。
三条件とも鎖のほかに積とその成分の2点を置いた。元の探索は各正の葉から個別にたどる。
新しい探索は葉の向きと供給元をたどる状態を分け、役割を2ビットで共有する。
計測外で双方の出力を照合した。次の時間は7回の中央値で、単位は µs。
[全測定値](exposure.tsv) はナノ秒単位。最初の列の長さは鎖の点の数である。

| 長さ | 個別に探索 `shared` | 共有して探索 `shared` | 個別に探索 `single` | 共有して探索 `single` |
|---:|---:|---:|---:|---:|
| 256 | 2,314.825 | 8.283 | 19.720 | 2.539 |
| 512 | 9,300.497 | 15.765 | 38.961 | 4.981 |
| 1,024 | 36,073.078 | 31.346 | 74.610 | 9.494 |
| 2,048 | 144,426.690 | 64.392 | 161.718 | 20.982 |

```sh
YULANG_EXPOSURE_TIMINGS=1 cargo test --release --locked -p yu-core \
  --features syntax --lib -- shared_cones --nocapture
```

測定には CPU 10、12、14、16、18 を許可した。`shared` の旧方式は1回、
それ以外は50回の探索を一標本にした。これは同じ部分を何度も読む負荷を切り出した実験である。
[回数の上界](../../../lean/UPPER.md) は例の鎖に限らず、循環や重複する辺にも成り立つ。

## 全体の検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`。
  `cargo test --locked -p yu-core --all-features --lib --tests` に
  `--config profile.test.package.yu-syntax.opt-level=1` を付けて1,940件成功、失敗0、除外12。
  [Playground](../../../web/playground/) の Wasm 11例とブラウザー26例が成功。
- `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例と出力器24本。
  Yulang 139,054宣言、SpecExamples 41宣言の公理監査に成功。
  公理を表示する入口に加えた117件は `propext`、`Classical.choice`、`Quot.sound` の範囲。
  論理の検査と別に `sh lean/Fresh/check.sh --rust` も実施した。
- [実装の照合](../../../.github/workflows/visibility.yml) の11本を全て実行。
  上界115種類、公開型7件、表示制約は16入力と循環グラフ1件を照合し、表示の改変20件を拒否した。
  関連出力121件と改変96件、通常 VM の10画像に対する33評価と改変23件を検査した。
  1,825種類の可視性の記録には通常 VM の61探索を含む。高階の命令列では
  40通りの操作順、改変80件、同じ印を持つ別の結果へのすり替え3件を検査した。
- [条件付きの解除](../2026-12-17-conditional-rows.py) は144入力2,812呼び出し、
  [中断と再開](../2026-12-18-resumptions/run.py) は592対で失敗なし。
  [境界をまたぐ試験](../2026-12-17-signed-callbacks.py) は599呼び出しで行の過小評価なし。
  実際に生じた効果より上界が広い228件を含む。行から効果を要求する回数は判別しない。

## 固定集合と時間

[原文](../../../tools/census/raw_runs.md) と [固定集合](../../../tools/census/runs.md)
は比較元と全件で同じ判定だった。runtime の置換は Y2 の試験側が行ったものだけを含む。

| 原文 | 型検査成功 | 正常実行 | 標準出力一致 | 負例の診断一致 |
|---|---:|---:|---:|---:|
| runtime 128 | 102 | 91 | 72 | 24 / 28 |
| うち fixture あり 27 | 27 | 25 | 22 | 2 / 2 |
| examples 34 | 29 | 29 | 25 | 該当なし |

固定610件は成功312、公開型の欠落0、診断298。内訳は
[前の記録](../2026-12-18-instructions/README.md) と同じ。
`Unknown` 128、`InconsistentTypes` 57、`Syntax` 43、`Unsupported` 38、
`UnboundRoleRow` 8、`Arity` と `BeforeInitialization` 各4、`Unhandled` 3、
`UnknownDeriveField`、`AmbiguousImpl`、`NonExhaustiveCase`、`UnresolvedMethod`、
`MissingImpl` 各2、`Ambiguous`、`UnsatisfiedDerive`、`ModuleLoad` 各1。

[推論と実行の計測](../../../tools/census/inference_time/) は CPU 10 に固定した。
`301c0cfdf` と今回で型が得られた193入力の推論時間の合計は基準 60.530 ms、今回 56.465 ms。
全体の速度差はビルドや CPU の状態によっても変わる。今回成功した312件の推論合計は 183.772 ms。
正常実行し Y2 の記録もある264件は推論 163.800 ms、実行 92.976 ms。
[保存された Y2 の値](../2026-12-15-check-types-census/dictionary-products/outcomes.csv) は
`build_poly` 74,224.4 ms、`execute` 14,757.864 ms。測定工程・環境が異なる参考値である。
