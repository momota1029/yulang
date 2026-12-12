# 監督の監査: dots-main v2（C782〜C789、d8d300164）

- goal-v2 凍結 5 ファイルの SHA-256 が integration の固定値と一致（Spec 1e57070f…、Main 34959130…、Smoke f0fcf1c4…、lakefile db8ab28e…、toolchain ca5f1f60…）。v2 の変更は Goal/Impl.lean（12,210 行）のみ。
- `lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` 成功（5 jobs）、`lake env leanchecker Goal.Main` exit 0。
- `main` = [propext, sorryAx, Quot.sound]（凍結時の sorry 1 個のまま）。`Impl.infer` = [propext, Quot.sound]。
- `Impl.infer_sound : Sound Impl.infer`（全入力の健全性）と `Impl.infer_principal_iff_complete : Principal Impl.infer ↔ Complete Impl.infer` を確認。公理は標準 3 つ（Probe.lean）。
- sorry・native_decide・implemented_by・extern・unsafe・axiom 宣言・partial def: Main の凍結 sorry 以外なし（Impl.lean 5098 行の "axiom" は docstring 内の語）。
- 所見: 完全性は構文の形ごとの認識器（scopedLambda, read path, alias let, symbolic case 等）で積み上げ中。v1 の一般的な発行＋全域判定の構成に寄せる指示を I-157 で出す。
