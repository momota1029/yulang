# 監督の独立監査（dots-main C776〜C777、2026-12-12）

対象: overlay `479797228`（C777 開始時、C776 の goal/ と同一）で文面監査、`a81fcf80b`（C777 完了）でビルド・実行監査。固定ファイルは integration/m1-final `04bdf5cff` から重ねた。

## 1. 固定ゴール — OK
- SHA-256 4 本一致（Spec f0aa1859…、Main 34959130…、lakefile f3c48418…、toolchain ca5f1f60…）。`Main.lean:11` の文面不変。
- `lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke Goal.ApplyPrincipal` 成功（106 jobs、`a81fcf80b`）。
- sorry/admit/native_decide/axiom は Main.lean:11 以外に宣言としてなし（文字列・英文の出現のみ）。
- 公理（`probe-output.txt`）: `main` = [propext, sorryAx, Quot.sound]、`Impl.infer` = [propext, Quot.sound]。

## 2. 完全性の定理 7 本の意味 — OK（条件つき定理として）
- 7 本とも結論は `∃ actual u, Impl.infer env e = .ok actual ∧ actual.Instance u ∧ Subtype u t`。実際の公開戻り値について、固定 Spec の `Typing`・`Scheme.Instance`・全 cast 表の `Subtype` で述べている。候補パケットのモデルだけを結論にするものはない。
- 前提に発行の成功・判定の肯定・モデルの存在を仮定していない。`complete_mixed_lambda_on_written_language` は Plain・書かれた言語への所属・型付け、言語所属は「読める」ことだけで肯定は型付けから導く。
- `complete_value_let_on_written_language` は帰納ステップ（右辺と本体の完全性を前提に取る）。let 全体の成功は仮定しない。
- `complete_port_spine_lambda`・`complete_repeated_record_argument`・`complete_allocated_port_tree`・`complete_projected_open_data`・`complete_called_projected_open_arrow` の追加前提はソース構文の条件だけ。非空虚性の例（`λx. x x`、`λx. ({7 = λy. y}.7) x` など）あり。
- 7 本の公理はすべて [propext, Classical.choice, Quot.sound]（証明側なので許容範囲）。
- 小さな指摘: `complete_repeated_record_argument`（ApplyPrincipal.lean:1661）と `Impl.implemented_returns_are_sound`（Impl.lean:625）に docstring がない。

## 3. main への帰着 — OK
- `ApplyPrincipal.fixed_statement_reduces_to_actual_completeness`（ApplyPrincipal.lean:1145–1147）が `(Sound ∧ Complete ∧ Principal) ↔ Complete Impl.infer` を証明。残る数学的義務は一般の `Complete Impl.infer` だけ。

## 4. 数値の打ち切り — OK（ソースの抜き取り）
- 固定の探索打ち切りは `FiniteGraphPacket.lean:8223` の `uncertifiedDepths := [2,3,4,1]` のみを確認。48 辺・128 行のガードは公開経路から到達しない旧定義に残るだけ。
- 注意: C773 の走査プログラムは分類 (c) を宣言名の接尾辞で決めている（`dots-cycle-773-numeric-audit.lean:53–58`）。(c) の件数だけでは「1 か所だけ」を独立に保証しない。完全な呼び出し閉包の再生成はしていない。

## 5. 健全性の反例探し — 見つからず
`probe-output.txt` のとおり、期待どおりの結果:
- untypable: Ω、let 版 Ω、let で束縛したレコードを呼ぶ、重複欄の先頭 `true` を呼ぶ、int・unit を呼ぶ、ない欄の射影、bool の欄の射影。
- ok: 引数を Int と Bool で 2 回呼ぶ、let 多相の id、関数かつレコードとして使う引数、let で別名にした自己適用、深い欄射影、重複欄の先頭を取る。
- ユニオンからの射影は、bool の case が無いため公開入口では未検査。

## 再実行
`/tmp` に dots-main の worktree を作り、integration/m1-final から固定 4 本と `Goal/Smoke.lean` を重ね、`goal/` で上記ビルド後に `lake env lean --trust=0 Probe.lean`。
