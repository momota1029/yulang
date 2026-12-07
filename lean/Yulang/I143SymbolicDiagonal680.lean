import Yulang.I143DiagonalObservation680
import Yulang.CommonEffectFormula

/-! The repeated-axis argument relation admits a symbolic cross comparison.
This is a positive alternative to finite type sampling and to trying to
encode the full observation union as an ordinary concrete Common type. -/
namespace Yulang.I143.C680.SymbolicDiagonal

open Yulang.I143.C679.NoFiniteProbes (edge inner)
open Common (Ty Row arrow Subtype rowLe)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)

theorem cross_comparison (p q : Ty) (ri ro : Row) :
    (∃ a, Subtype (arrow p ri q ro) (inner a)) ↔
      Subtype q p ∧ rowLe ro Common.rowEmpty := by
  constructor
  · rintro ⟨a,h⟩
    have component := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h
    exact ⟨Common.subtype_trans component.2.2.1 component.1,component.2.2.2⟩
  · rintro ⟨sub,row⟩
    refine ⟨q,(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ?_⟩
    exact ⟨sub,Common.rowEmpty_le _,Common.subtype_refl _,row⟩

structure Query (α : Type) where
  argument : TyTerm α
  result : TyTerm α
  incoming : RowTerm α
  outgoing : RowTerm α

def Query.original (q : Query α) : Formula scopes α :=
  let a : TyTerm (α ⊕ Fin 1) := .var (.inr 0)
  let observed := TyTerm.arrow (q.argument.rename Sum.inl) (q.incoming.rename Sum.inl)
    (q.result.rename Sum.inl) (q.outgoing.rename Sum.inl)
  .existsTypes 1 (.core (.tyLe observed (.arrow a .empty a .empty)))

def Query.compile (q : Query α) : Formula scopes α :=
  .and (.core (.tyLe q.result q.argument)) (.core (.rowLe q.outgoing .empty))

theorem Query.exact (q : Query α) (e : α → Computation) :
    (q.compile (scopes := scopes)).Holds e ↔ (q.original (scopes := scopes)).Holds e := by
  have witness : (q.original (scopes := scopes)).Holds e ↔
      ∃ a, Subtype (arrow (q.argument.eval Common.model e) (q.incoming.eval Common.model e)
        (q.result.eval Common.model e) (q.outgoing.eval Common.model e)) (inner a) := by
    unfold Query.original
    simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,
      TyTerm.eval_rename,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    constructor
    · rintro ⟨ls,h⟩
      exact ⟨ls 0,h⟩
    · rintro ⟨a,h⟩
      exact ⟨fun _ => a,h⟩
  exact (cross_comparison _ _ _ _).symm.trans witness.symm

/-- The projection at depth three distinguishes equal and unequal tags.
This agrees with the symbolic comparison above, but is not the same
as packing a repeated-axis universal into an ordinary alternative. -/
theorem symbolic_tag_check (i j : Nat) :
    DiagonalObservation.ideal i j ↔ i = j :=
  DiagonalObservation.ideal_exact i j

end Yulang.I143.C680.SymbolicDiagonal
