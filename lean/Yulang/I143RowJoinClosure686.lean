import Yulang.I143RowDNF686

namespace Yulang.I143.C686.RowJoinClosure
open Common (Row rowLe rowJoin)
open CommonEffectRequestGeneration (RowExpr)
open CommonSignedExpressionPool (evaluate)
open CommonSignedUnionCompilation (upperEval upper_member Problem Models)

def merge {α : Type} (a b : α → Row) : α → Row := fun x => rowJoin (a x) (b x)

def interpretation {α : Type} (a : α → Row) : α → CommonEffectRequestGeneration.Computation :=
  fun x => (.base .unit,a x)

theorem eval_merge (f : RowExpr s α) (a b : α → Row) :
    f.eval (interpretation (merge a b)) =
      rowJoin (f.eval (interpretation a)) (f.eval (interpretation b)) := by
  induction f with
  | var => rfl
  | empty =>
    funext p
    exact propext ⟨Or.inl,fun h => h.elim id id⟩
  | head =>
    funext p
    exact propext ⟨Or.inl,fun h => h.elim id id⟩
  | union u v iu iv =>
    simp only [RowExpr.eval,iu,iv]
    funext p
    simp [rowJoin,or_assoc,or_left_comm]
  | protect k m t ih =>
    simp only [RowExpr.eval,ih]
    rfl
  | release k m t ih =>
    simp only [RowExpr.eval,ih]
    rfl
  | residual h t ih =>
    simp only [RowExpr.eval,ih]
    funext p
    exact propext (by simp [rowJoin,CommonSignedRows.commonResidual,or_and_right])

theorem eval_problem_merge (f : RowExpr s (Fin n)) (a b : Fin n → Row) :
    evaluate (merge a b) f = rowJoin (evaluate a f) (evaluate b f) :=
  eval_merge f a b

theorem upper_merge (f : Core.PresenceGeneration.RowTerm (Fin n)) (a b : Fin n → Row) :
    upperEval (merge a b) f = rowJoin (upperEval a f) (upperEval b f) := by
  funext p
  apply propext
  rw [upper_member]
  change (∃ j ∈ CommonSignedUnionCompilation.upperVariables f, a j p ∨ b j p) ↔
    upperEval a f p ∨ upperEval b f p
  rw [upper_member,upper_member]
  constructor
  · rintro ⟨j,m,h⟩
    exact h.elim (fun x => Or.inl ⟨j,m,x⟩) (fun x => Or.inr ⟨j,m,x⟩)
  · rintro (⟨j,m,h⟩|⟨j,m,h⟩)
    · exact ⟨j,m,Or.inl h⟩
    · exact ⟨j,m,Or.inr h⟩

theorem models_merge (p : Problem s n) (a b : Fin n → Row)
    (first : Models p a) (second : Models p b) : Models p (merge a b) := by
  intro c m
  rw [eval_problem_merge, upper_merge]
  intro pulse member
  exact member.elim (fun a => Or.inl (first c m pulse a)) (fun b => Or.inr (second c m pulse b))

abbrev Relation := Row → Row → Prop

def JoinClosed (p : Relation) : Prop :=
  ∀ a b c d, p a b → p c d → p (rowJoin a c) (rowJoin b d)

def projected (p : Problem s n) (left right : Fin n) : Relation :=
  fun a b => ∃ rows : Fin n → Row, Models p rows ∧ rows left = a ∧ rows right = b

theorem projected_closed (p : Problem s n) (left right : Fin n) :
    JoinClosed (projected p left right) := by
  rintro a b c d ⟨u,okU,ul,ur⟩ ⟨v,okV,vl,vr⟩
  exact ⟨merge u v,models_merge p u v okU okV,
    by rw [merge,ul,vl],by rw [merge,ur,vr]⟩

end Yulang.I143.C686.RowJoinClosure
