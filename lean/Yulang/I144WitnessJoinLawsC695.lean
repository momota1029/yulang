import Yulang.I144ConcreteWitnessControlsC695

namespace Yulang.I144.C695.Concrete
open C694 (Output RowCode Shape Closed eval)
open CommonEffectRequestGeneration (Declaration)
open Core.PresenceGeneration (Comp)

theorem row_support_exact (os : List Output) (j : Common.Occurrence) :
    (joinRows os).model j ↔ ∃ o ∈ os, o.row.model j := by
  induction os with
  | nil => simp [joinRows,RowCode.empty,Common.rowEmpty]
  | cons a as ih =>
    change a.row.model j ∨ (joinRows as).model j ↔ _
    rw [ih]
    constructor
    · rintro (first | ⟨o,hit,last⟩)
      · exact ⟨a,List.mem_cons_self,first⟩
      · exact ⟨o,List.mem_cons_of_mem _ hit,last⟩
    · rintro ⟨o,hit,present⟩
      rcases List.mem_cons.mp hit with rfl | rest
      · exact Or.inl present
      · exact Or.inr ⟨o,rest,present⟩

theorem row_join_least (os : List Output) (out : Common.Row) :
    Common.rowLe (joinRows os).model out ↔
      ∀ o ∈ os, Common.rowLe o.row.model out := by
  constructor
  · intro h o mem
    exact Common.rowLe_trans (each_row_below os o mem) h
  · intro h j found
    obtain ⟨o,mem,emitted⟩ := (row_support_exact os j).mp found
    exact h o mem j emitted

theorem upper_exact_of_code (o : Output) (p : Shape.Quote o.value)
    (h : quote o.value = some p) : eval (upper o) = o.value.model := by
  simp only [upper, h]
  exact p.property

theorem union_least_of_reified (os : List Output)
    (all : ∀ o ∈ os, (quote o.value).isSome = true) (out : Common.Ty) :
    Common.Subtype (eval (joinTypes os)) out ↔ ∀ o ∈ os, Common.Subtype o.value.model out := by
  constructor
  · intro h o mem
    exact Common.subtype_trans (each_type_below os o mem) h
  · intro h
    induction os with
    | nil => exact CommonEffectTypeNormalisation.bottom_subtype _
    | cons o os ih =>
      have yes := all o List.mem_cons_self
      cases e : quote o.value with
      | none => simp [e] at yes
      | some p =>
        have head : Common.Subtype (eval (upper o)) out :=
          Eq.mpr (congrArg (fun v : Common.Ty => Common.Subtype v out) (upper_exact_of_code o p e)) (h o List.mem_cons_self)
        exact (Common.common_union_is_join _ _ _).mpr
          ⟨head,ih (fun x mem => all x (List.mem_cons_of_mem _ mem)) (fun x mem => h x (List.mem_cons_of_mem _ mem))⟩

theorem pointwise_frame_support (d : Declaration Empty) (input : Output) (os : List Output) (j : Common.Occurrence) :
    ((C694.residual d input).join (joinRows os)).model j ↔
      (C694.residual d input).model j ∨ ∃ o ∈ os, o.row.model j := by
  change (C694.residual d input).model j ∨ (joinRows os).model j ↔ _
  exact or_congr Iff.rfl (row_support_exact os j)

theorem emitted_after_residual (d : Declaration Empty) (input : Output) (os : List Output)
    (q : Output) (hit : q ∈ os) (j : Common.Occurrence) (emitted : q.row.model j) :
    ((C694.residual d input).join (joinRows os)).model j :=
  (pointwise_frame_support d input os j).mpr (.inr ⟨q,hit,emitted⟩)

end Yulang.I144.C695.Concrete
