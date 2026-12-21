# 選択的 CPS と継続の再開

実験用の処理系。検査済みの [Term](../../../crates/yu-core/src/effect/bytecode.rs)
一つから入口と復帰ラベルを作り、[既存 VM](../../../crates/yu-core/src/effect/bytecode/machine.rs)
と同じ入力で比較する。通常の `yulang` コマンドからは呼び出さない。

## 実行

リポジトリのルートで実行する。依存ライブラリを初めて取得する場合は
`cargo fetch --locked` を先に実行する。`run.sh` はオフラインで `yu-core` をビルドし、
そのライブラリに対して試作をコンパイルする。生成物は `CARGO_TARGET_DIR` に置く。

```sh
rustfmt --edition 2024 --check tools/continuations/cps/main.rs
tools/continuations/cps/run.sh test
tools/continuations/cps/run.sh bench
```

[差分検査](differential.rs)の比較対象には、未処理の要求が持つ符号付きの保護状態も含む。
[再開の検査](tests.rs)は同じ継続の複数回の使用、異なる呼出側、応答中の再捕捉を扱う。
[保存区間の検査](slice_tests.rs)は私有フレームと共有区間の境目、領域の共有と解放を調べる。
[計測器](measure.rs)は結果を照合し、暖機一回と続く三回の中央値・範囲を出す。
変換時間は含まない。[比較記録](../../../notes/verification/2026-12-21-continuation-slices.md)を参照。

## 呼出規約

1. [変換器](lower.rs)がオペランドの評価を直接返せる区間と、中断し得る区間に分ける。
   後者の復帰先にラベルと必要な環境だけを渡す。関数の引数は未評価のまま残す。
2. [宛先の解析](route.rs)が、直近の設置までの相対位置、または必ず通過する段数を求める。
   A しか要求し得ない区間では、A の設置より内側で確実に保存されるフレームが再開後も使える。
   未知の適用、保護境界、共有命令の入口では外側の仮定を捨てる。
3. [実行ループ](execute.rs)は直接評価とラベルへの復帰を切り替える。
   継続を呼ぶときは現在の呼出側で応答を評価する。その間に中断すれば、元の継続へ応答を
   渡す処理も保存対象に入る。
4. [実行時の探索](evidence.rs)は現在の復帰先から腕を選ぶ。捕捉した値は以前の呼出側の
   絶対位置を持たない。[区間の共有](slices.rs)は各呼出側が私有の読取位置を持つ。

| 計測名 | 実行方式 |
| --- | --- |
| `vm` | 既存のバイトコード VM |
| `full`、`full+ev` | 全オペランドに復帰先を用意し、全走査または全操作の索引で探索 |
| `select`、`select+ev` | 選択的 CPS と同じ二種類の探索 |
| `jump`、`jump+ev` | 相対位置を使い、残りを走査または動的な操作だけの索引で探索 |
| `bulk` | `jump` と同じ宛先を使い、連続するフレームをまとめて転送 |
| `slices` | `jump` と同じ宛先を使い、保存区間を読みながら必要なフレームを複製 |
| `adaptive` | 復帰ラベルの要求の要約と保存区間の平均長から、再開ごとに一括転送と共有を選択 |

`bulk` と `slices` は同じプログラムに対して個別に選べる。保存方法の比較はこの二つを使う。
既定の言語仕様は [§5.2–5.4](../../../spec/05-effects.md) に従う。
Script からの自動変換、再帰グループ、外部のホスト呼出しやガード付きの腕は対象外。
実行回数の制限は試験用で、両実行系の中断予算の一致は要求していない。

## 核

- [CallingEvidence](../../../lean/Yulang/CallingEvidence.lean) は操作に応じて調べるフレームを絞った探索と再設置を扱う。
- [SelectiveCalls](../../../lean/Yulang/SelectiveCalls.lean) は値・要求・ペアの変換に対する観測の一致を扱う。
- [SelectiveEvidence](../../../lean/Yulang/SelectiveEvidence.lean) は既知の形状からの宛先選択を扱う。
- [ContinuationSlices](../../../lean/Yulang/ContinuationSlices.lean) は分割した列からの読取り、捕捉と再接続、相対位置での選択、保存配列の大きさを扱う。

Rust の変換器が全ての入力で正しい形状を生成すること、参照カウントによる実装全体との対応は未証明。
