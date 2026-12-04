# C635 / I-126: A の元バイト対応を証明、B の固定版を反証

I-126 の最初の周。最新 `integration/m1-final` は `f180f13eb53378c01c3cc5f9e93ddef63227e230`。I-124 の監督役監査を読み、I-125 は開始していない。[固定前の guard・元側の対応表](../design/i126-c635/inventory.md)。新しい固定点は `85585fa1858355ccc6c745440cb9ef7210427b8d`。旧凍結命題・ソースは変更していない。

## A: 二入力の呼出しで candidate と投影到達を前提にしない

- `written_only_i126_holds635` は `ScopedWrittenOnlyMultiI126635` の元 UTF-8・実出現から受理報告、受理報告から独立元関係の両方向。二入力側の `PairMatch`／`RawCycleAtPosition` の選言と `RawProjectionPhase` を入力から外した。名目宣言や本体・where の構文上の条件、旧一件の release とその書かれた prelude は保つ。prelude 自体が成り立たない任意のファイルの結果までは主張しない。
- `election_written_exact635` が no-match と候補の不在を両方向で対応付け、早い K2 と選出・曖昧を保つ。`phase_written_exact635` は旧断片の投影処理の可否を結果として別に扱う。未到達を展開済み等式や言語全体の診断に置換しない。 `swapped_arg_gets_no_match635` は実引数だけを入れ替えた正準ファイルに固定命題を適用し、一致も循環も無い結果を証明した。

## B: （a）物理端点から組み立てる。固定上位命題は反証

- `physical_recovery_from_bytes635` は実引数の ID・byte span・shape と、対応する head の宣言行・span・位置を照合。 `physical_slot_injective635`、`physical_graph_models635`、`anchored_physical_graph_models635` は実端点／需要と regular model の割当てを接続し、旧 §10.23 の実 solver で全モデルの iff を証明。固定行の二位置の等式までで、一般名目・list の意味や role 選出の主要性は主張しない。
- `direct_right_bytes_and_physical635` は右側が直接の再帰端点で、名目の左側より物理番号が先になる別の実ファイルに適用。番号付けと compact graph が変わり、K2 を選出と取り違えない。実端点・head span・出現の差し替えはいずれも拒否する。
- ただし固定した `ScopedPhysicalModelBridgeI126635` の条件付き iff に括弧が不足していた。物理割当てを満たさない場合にも solver 側の成立を要求する。 `frozen_physical_model_bridge_refuted635` は、入れ子の実ファイルに受理報告と該当 head があることを示し、需要を `any`・実端点を `never` とした反例で固定された B を反証。合成命題も `frozen_i126_combined_refuted635` で反証済み。独立の A と上記の正しく括った補題は有効。
- 固定版を編集せず、[二箇所の括弧だけを直して別名で固定する質問](../questions/2026-12-05-c635-i126-physical-implication-scope.md)を出した。B の再固定と I-125 には進まず、返事を待つ。言語仕様の新しい判断はしていない。

## 検証と公開

- `work/dots-main` のみ。主要な公開点 `a5accde681374ffd9c5102865dc38f7994887a53` から21パスを厳密に照合。固定 A/B の blob はそれぞれ `dbd3c6ee5b92638f09db9a4998b15b1e9d133a50`, `d7f50b3e3a0cfb56decfc93ed9442b9d6866aecf` のまま。
- Lean 4.35.0、`-j1 --trust=0 -DwarningAsError=true`。公開から取り直した新しい作業領域で、既存固定依存の上に七つの本体モジュールと二つの fixture モジュールを再構築。[16件の公理照会](../design/i126-c635/axioms.txt)は標準三公理のみ。[43件の実行確認](../design/i126-c635/runtime.txt)を再実行し、監査・実行ログが一致した。[読み戻し](../design/i126-c635/readback-log.txt)。最初の runtime 草稿で別の安全な勝者を row 13 と仮置きした検査は失敗し、正しい row 14 で改めて成功した。その失敗を成功件数に含めていない。
- 全 `lake build`、`verify-lean.sh`、Yulang2 実機、Rust は実行なし。スコープは単一 release・投影一つ・二つの普通の位置・正則 solver 等式。使用量枠は不明。

開始 2026-12-04T18:33:34.084Z、検証済み終了記録 2026-12-04T18:44:54.706Z（11.34 分）。
