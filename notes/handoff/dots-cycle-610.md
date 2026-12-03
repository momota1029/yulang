# Yulang C610：I-116 の固定定理と、実書き込み位置を照合する検査器

## 今回の到達点

- **凍結済み I-116 本命（案2）**：型・前提を変更せず `I116.SurfaceNoFalseRejectionA594I116` を
  `Canonical610.Legacy.unchanged_surface_no_false_rejection_A594I116_holds` で証明。
  証人 `frozenWitnessRunner` は元ファイルと呼出し位置から実際の Packet を作り直す。
  対象の全呼出しで入口の真偽と既存の証拠条件が同値。独立なソース規則で正とされた全呼出しには
  同じ入口で通る報告・配線・書き込み後モデルが存在する（健全性・完全性。言語全体の主型性ではない）。
- **物理番地を照合する別の定理**：`scoped_canonical_original_file_checker_holds`。
  元バイト列から下げ直し、子なしの実際の 0/1 書き込みと、本物の子をもつ実際の 2 書き込みを一つの
  ファイル入口で検査する。受理 iff `ExactFileEvidence ∧ OriginalPhysicalWire`。
  正例の存在も全対象について証明。入力者の整形式性・デコード済み File・CallAt を仮定しない
  バイト列入口版も証明した。
- **両境界が異なる実例**：実際の子なし `azure` は 24 番に書く。同じ Packet・報告・ステップでも
  30 番は旧条件を満たす別のモデルを作れる。物理検査器は 30 を拒否する。
  したがって、報告ごとに配線を一つしか許さない検査器は、この lowering では旧条件の iff を実装できない。
  旧命題は弱い検査器を証人として許すので矛盾しない。コンパイラの採用方針は決めていない。
- **報告の再利用不可**：同じ元バイト列で異なる呼出し位置なら、元報告だけを持ち込み
  配線を送り先向けに作り直しても通らない。旧条件のファイル入口でも同様（物理番地の一致は別問題）。

## 証明の要点と受け入れ条件

- 片方の実行票が取れたときはもう片方は取れず、報告の位置・辞書・本体位置・ステップも一意。
  報告と配線が正しければ計算で再現でき、計算からは原本の read と同じ証拠が得られる。
  新しい受理規則を先に使って型出力や子を作ってはいない。前段の実 read が先で、参照規則との照合は後。
- 凍結命題の証人は書き込み行の第1成分（番地）だけを比較から外し、行の順序と内容、
  生の方程式番地列、空の前段ステップ、後段ステップを厳密に比較する。
  元の receiver/item/recursive の return と RHS を保護し、書き込み先の重複を拒否する。
  元の適合モデルを有限個の相異なる新規スロットに閉じた値で上書きすれば、元の制約を全部保ち、
  各追加行も同時に満たす（補助定理）。従って存在モデルは呼出し側の仮定ではない。
- §6.4/I-116 の、実際に head が一致する impl を持つ role だけ選ぶ条件はそのまま。
  impl の無い Spare の正例に、変更していない最後の定理そのものを当てはめた。
  子／根の曖昧、到達した再帰 where、後段不一致の区別を維持。後段不一致は子の先行書き込みを
  保つが release の証拠にはならない。
- 追加の設計説明：[二つの境界](../design/dots-cycle-610-two-i116-boundaries.md)。

### 監督側が読む順序（既存段との対応）

1. **S1–S3**：`recoverLexicalTransfer_iff_original_reference` で原本の字句列、
   `unchanged_scoped_s2_ordinary_source_lowering_holds` で予約と生の行、
   `unchanged_scoped_s3_original_declaration_lowering_holds` で宣言を再計算。
2. **S4–S5**：`one_original_input_prepares_all_four_stages_without_selection` の適合モデルと
   `unchanged_scoped_s5_original_list_roster_holds` の実 roster を使用。C609 の
   `every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence` が二つの正の write path を束ねる。
3. **最終入口**：C610 の `check_original_bytes_iff_exact_fitted_physical_evidence` と
   `legacy_view_accepts_exactly_the_frozen_file_evidence_at_this_lowering` を比較すれば、
   差は物理番地か別の相異なる新規番地かに限る。裸の Packet からの認証はどちらの定理の対象でもない。

## Yulang2 と範囲

`work/dots-audit`（55574b6052ef1534fd0fc36d6d3617ebede59a0e）の
`notes/audit/x-oracle.md`（0d75bdb801151589d5aeef453fd6b7dfa414baec）で X7/X9/X10 を再照合。
旧実機の構文・通常の正則根の差のため、どちらのファイル証拠や物理番地の妥当性を裏づける例でもない。
今回の結論は公式 Lean の原本経路からで、旧実機を仕様判定に流用しない。
現行 `spec/06-roles.md` §6.4 は 56a831b3c71889288250e41eab640d770d172ff4。
凍結定義、Rust、spec、main、integration は未変更。外から渡した裸の Packet は認証しない。
多子、関連型 default、直接 projection 糖衣、任意の signed/row、再帰 where の新しい意味には広げない。

## 検証

公式 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）。新規 13 本の実装・証明モジュールと
3 本の監査モジュール。43 個の主要宣言を `-j 1 --trust=0 -DwarningAsError=true` で確認し、
標準公理以外は使っていない。局所と GitHub の読み戻しで、同じ Git blob の 4,535 依存
（キャッシュ照合 4,371、独立の厳格再構成 164）を使った。コマンド：
`bash compile-new.sh`、`bash compile-frozen.sh`、`bash run-archive.sh "$PWD"`、
`bash run-frozen.sh "$PWD"`、追加のバイト再利用モジュールと生成行列を同じ公式 lean で実行。
[出力と Git blob 一覧](verification/c610/)。

- 既存パーサー出力から保存済みの原本 73 件：書き込みなし 38、2 書き込み 22、後段不一致 2、その他非正 11。
  子なしの 1 書き込みは別の実際の `azure` 例で確認。合成の別系列 32 件：2 書き込み 4、その他 28。
  物理入口はこの二系列の各正例で 13 個の単独フィールド改変を拒否（780 + 52）。
- 凍結条件の証人でも 73 件（正 60・非正 13）と 32 件（正 4・非正 28）を再生。
  実番地と新規番地の数の入れ替え／重複、元の保護スロット、異なる二つの値の行順を対照検査した。
- 新規の独立生成行列 135 件：正 35（うち異なる二つの値 14）、後段不一致 14、その他の範囲内拒否 56、
  範囲外 30。両入口とも元番地の正例を取り、別の新規番地は凍結側のみが取った。
  同一原本にある別々の呼出しに、報告だけを移す対照も拒否。
- パーサー出力は保存済み原本の再生。今回は Rust の再ビルドや新しいパーサー実行をしていない。
  作業ブランチ向けの独立した focused 検証であり、全体の Lake/verify-lean.sh と監督側の統合確認は未実施。

## 次

[引継ぎ](../design/dots-cycle-610-next-after-i116.md)。同じ固定命題の証明強化を繰り返さず、監督の
独立検査と最新 inbox を先に確認する。物理入口にするかの設計判断は保留のまま。全言語への拡張や
Rust 組み込みをこの verifications から推定しない。

## 公開履歴

開始 2026-12-03T14:34:30.809Z。封印時点 50.03 分。
A `9336f7605b915dc148daf8426b18b5de6f77ff4d`、B `4acdd45151e97898219019551e63a204d6935f64`、C `04afc086e2519f6444a00b897fc31d8eacc6c88b`。途中分と最終分を `work/dots-main` のみに公開。
