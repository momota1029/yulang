import Forward
import Backward

/-!
# 非空性の決定と適用範囲

形の保証と否定判定に仮定は要らない。肯定判定には部分型行の
右辺だけを制限する。判定の対象は元のスキームの非空性である。
-/
open Yulang.Goal StageB
set_option autoImplicit false
namespace DotProbe

/-- 変換後はどのスキームも発行形になる。 -/
theorem normalize_shape (s : Scheme) : EmittedShape (normalize s) := by
  unfold normalize
  split
  · assumption
  · exact List.all_eq_true.mpr fun b hb => Lift.basic_check (Lift.basic_expand s b hb)

/-- 元の証人があれば、変換後も非空である。 -/
theorem normalize_forward (s : Scheme) (h : ∃ t, s.Instance t) :
    ∃ t, (normalize s).Instance t := by
  unfold normalize
  split
  · exact h
  · exact Lift.forward h

/-- 全部分型行の右辺が単純なら、変換はインスタンスの存在を保ち、反映する。 -/
theorem normalize_instances (s : Scheme) (e : eligible s = true) :
    (∃ t, (normalize s).Instance t) ↔ ∃ t, s.Instance t := by
  refine ⟨?_,normalize_forward s⟩
  unfold normalize
  split
  · exact id
  · exact Lift.backward e

/-- 右辺を制限しなくても、拒否は元のスキームの空性を意味する。 -/
theorem totalDecision_reject (s : Scheme) (b : totalDecision s = false) :
    ¬ ∃ t, s.Instance t := by
  intro h
  have yes : totalDecision s = true :=
    (decideScheme_iff (normalize_shape s)).mpr (normalize_forward s h)
  simp [b] at yes

/-- 部分型行の右辺が単純なら、真偽は元のスキームの非空性と一致する。 -/
theorem totalDecision_iff (s : Scheme) (e : eligible s = true) :
    totalDecision s = true ↔ ∃ t, s.Instance t :=
  (decideScheme_iff (normalize_shape s)).trans (normalize_instances s e)

/-! ## 部分型の右辺に現れる和と交差

右辺の和を上界で置き換えると、両枝よりも大きい any を選べる。
右辺の入力の交差を下界で置き換えると、両枝よりも小さい never を選べる。
-/

/-- 空の変数環境で any を二原子の和と比較する。 -/
def badUnion : Scheme := ⟨0,[.subtype .any (.union .int .bool)],.unit⟩

/-- 右辺の和を許すと、変換後だけが非空になる。 -/
theorem right_union : totalDecision badUnion = true ∧ ¬ ∃ t, badUnion.Instance t := by
  constructor
  · apply (decideScheme_iff (normalize_shape badUnion)).mpr
    apply Lift.witness
    let w : Assignment 1 := fun _ _ => .any
    refine ⟨w,fun _ _ => G_any _,?_⟩
    change ∀ r ∈ ([.subtype .any (.param 0),.subtype .int (.param 0),
      .subtype .bool (.param 0)] : List (Bound (Fin 1))), Lift.Strong w r
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨fun _ => G_any _,fun _ => G_any _,fun _ => G_any _⟩
  · rintro ⟨_,σ,_,rows,_⟩
    exact (union_counterexample 0).2 (rows _ List.mem_cons_self)

/-- 右辺の矢印の入力だけに交差がある例。 -/
def badDomain : Scheme :=
  ⟨0,[.subtype (.arrow .int .unit) (.arrow (.inter .bool .any) .unit)],.unit⟩

/-- 部分型の右辺の入力で交差を下界に緩めても偽陽性になる。 -/
theorem right_domain : totalDecision badDomain = true ∧ ¬ ∃ t, badDomain.Instance t := by
  constructor
  · apply (decideScheme_iff (normalize_shape badDomain)).mpr
    apply Lift.witness
    let w : Assignment 1 := fun _ _ => .never
    refine ⟨w,fun _ _ k t _ => never_holds k t,?_⟩
    change ∀ r ∈ ([.subtype (.arrow .int .unit) (.arrow (.param 0) .unit),
      .accepts (.param 0) .bool,.accepts (.param 0) .any] : List (Bound (Fin 1))), Lift.Strong w r
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨fun _ => G_arrow (fun k t _ => never_holds k t) (fun _ _ h => h),
      fun _ k t _ => never_holds k t,fun _ k t _ => never_holds k t⟩
  · rintro ⟨_,σ,_,rows,_⟩
    have sub : Subtype (.arrow .int .unit) (.arrow (.inter .bool .any) .unit) :=
      rows _ List.mem_cons_self
    -- 空表で bool 引数を渡す観測を選ぶ。
    have fit : Accepts CastTable.empty (.arrow (.inter .bool .any) .unit) (.arrow .bool .unit) :=
      G_arrow (G_inter.mpr ⟨by intro k t h; cases k <;> cases t <;> exact h,G_any _⟩)
        (by intro k t h; cases k <;> cases t <;> exact h)
    have arg := sub CastTable.empty _ fit 1 (.call .bool .trivial)
      ⟨fun _ h => h,True.intro⟩
    exact (arg.1 .int (Or.inl rfl)).elim (fun e => nomatch e) (fun h => h)

#print axioms normalize_shape
#print axioms normalize_forward
#print axioms normalize_instances
#print axioms totalDecision_reject
#print axioms totalDecision_iff
#print axioms right_union
#print axioms right_domain
end DotProbe
