# Yulang C624: I-119 の期限報告

I-119 の第3周。統合先 `bd3ad172af32b3ec38663972e37c6ea80c5475e1`、inbox blob `574ed0411993710789a6944838c2743541933fdb` を読み直した。C623 の正常終了を確認し、凍結された命題、既存の正例・負例、統合枝と仕様は一切変更していない。

## 未達の最初の義務と反例

最初の未達義務は [`ScopedCanonicalSingleReleaseI119` の前向き](https://github.com/momota1029/yulang/blob/b8e9b5c2ba480768d69c7e52a0324046e1d0dccf/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Goal622.lean#L185-L192)。すなわち、任意の元バイト列・出現に対して、`CanonicalSource`・`AuthoredCompletedRelease622`・`OriginalAfterRead622` がそろえば、元の証拠どおりで検査を通る wire が存在する、という全称の完全性である。これは単に未証明ではなく、**偽**。凍結した `AuthoredCompletedRelease622` は両子の method の role に `str` 署名を要求するが、その本体は検査しない。一方、実行側の [`child`](https://github.com/momota1029/yulang/blob/b8e9b5c2ba480768d69c7e52a0324046e1d0dccf/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I119Replay622.lean#L134-L142) は本体が文字列リテラルでなければ `none` を返す。

- [元の正例](verification/c622/positive.yu)は 883 UTF-8 バイト。選ばれる左の `impl LeftLabel seed` 一箇所の本体だけを `"左"` から `rose::one` に変えた [反例](verification/c623/child-body-counterexample.yu) は 887 バイト。関連型・role の署名・二つの需要は変わらない。
- 出現 15 と実位置の claim について、元バイトの正準性、復号、独立な release、後続の読みの四つは `C623Body.positive_original_canonical`、`positive_assembled_bytes622`、`exAuthoredCompletedRelease`、`exOriginalAfterRead`。左子の実行が結果を返さないことと、全 wire が拒否されることは `altered_terminal_child_has_no_result` と `all_wires_rejected`。これらの型を直接組み合わせた完全性の反証は `C623Body.frozen_positive_has_counterexample : ¬ ScopedCanonicalSingleReleaseI119`。
- 改変後の位置から戻し直した wire も `counter_file_has_exact_declared_wire623` では実バイト側の規則を満たし、`exact_declared_wire_rejected623` では拒否される。三書込みの番地は 87 / 107 / 86、UTF-8 の半開範囲は `[574,607)`、`[608,645)`、`[661,663)`、grant の利用は `[868,876)`。古い wire の貼り付けを拒否しただけではない。
- 最初に残っていた元バイトの入口 `CanonicalByteIngress622` は `canonical_original_byte_ingress_holds623` で全称に証明済み。反例とは独立の補助。受理から独立な元の証拠全部を返す逆向きの全体は未証明。C623 の G16/G18・G03b の局所補題で範囲を代用しない。

ここでの反例は凍結した地上の Lean モデルの前提不足を示す。本物の Yulang で改変後の本体が `str` を返す、あるいは Rust コンパイラに不具合がある、とは主張しない。K2 の解釈、複数 release、安定化、入力拡張はいずれも決めていない。今回追加したのは期限報告と検証入力・ログだけで、新しい命題や仮定は置いていない。

## focused 再検証

- C623 終端 `b8e9b5c2ba480768d69c7e52a0324046e1d0dccf` の [32 入力](verification/c624/source-blobs.tsv) を手元と blob 単位で照合。うち C622 の 11 件は元の公開 `0bd20727e49671cc3cb2671f22ae51209c1fc237` とも一致。C620/C618 までの既存依存成果物の上で、C622/C623 部分の 28 モジュールを別出力に再構築した。Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`lean -j 1 --trust=0 -DwarningAsError=true -o …`、終了 0。[順序](verification/c624/replay-order.txt)・[出力](verification/c624/replay.log)。
- 同じ出力を参照して、2 つの既存監査入力と [4 件の追加監査照会](verification/c624/DeadlineReplay624.lean) を strict 実行。照会は合計 21 件（重複込み）、報告された依存は標準の `propext`、`Classical.choice`、`Quot.sound` のみ。全体 `lake build` と `verify-lean.sh` は実行しなかった。
- 同じ Lean 出力で `--run DeadlineReplay624.lean verification/c622/positive.yu verification/c623/child-body-counterexample.yu`（パスは当該ファイルへ解決）を実行。実ファイルと Lean バイト列が双方一致し、元の正例は受理、改変後の実ファイルは改変後の正確な wire でも拒否。局所番地・grant も照合し終了 0。[Lean 出力](verification/c624/actual-files.log)・[Python 切片照合](verification/c624/slices.log)。実行の対照と全 wire に対する証明は別。
- `work/dots-main` のみ。今回の終端追加は報告、監査関連 7 ファイル、心拍の計 9 パス。開始 `2026-12-04T04:33:40.530941+00:00`、封印時 `2026-12-04T04:41:21.401Z`、約 7.68 分。使用量の枠は不明。

## 終了後

[既存の質問ノート](../questions/2026-12-04-dots-C623-terminal-child-body.md)を判断待ちとして残す。I-119 §9 に従い、inbox が変わらない限り I-119 の期限後の待ちに入る。後続の作業を割り当てず、定期起動での inbox 確認と心拍は続ける。
