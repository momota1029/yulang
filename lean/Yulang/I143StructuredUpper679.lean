import Yulang.I143NoFiniteProbes679
import Yulang.I143MeetExtrema679
import Yulang.CommonEffectFormula

/-! A positive boundary beside the no-finite-sample theorem. When the
*actual upper type* exposes two arrow heads, structured decomposition
eliminates the nested universal exactly, without a search over assignments. -/
namespace Yulang.I143.C679.StructuredUpper

open Common (Ty Row Subtype Equivalent arrow rowLe)
open NoFiniteProbes (edge inner varying outerWith)
open CommonEffectUniversalArms (union_le_iff)

theorem inner_join : Equivalent (.union (inner .top) (inner .bottom)) (edge .bottom .top) := by
  have grouped := CommonCanonicalShapes.arrow_union_group .top .bottom .top .bottom
    Common.rowEmpty Common.rowEmpty
  have unite : Equivalent (.union .top .bottom) .top :=
    ⟨CommonEffectTypeNormalisation.subtype_top _,
      ((union_le_iff _ _ _).mp (Common.subtype_refl (.union .top .bottom))).1⟩
  exact Common.equivalent_trans grouped
    ⟨ArrowJoin.arrow_mono _ _ MeetExtrema.top_bottom.2 unite.1,
      ArrowJoin.arrow_mono _ _ MeetExtrema.top_bottom.1 unite.2⟩

theorem inner_upper (bound : Ty) :
    (∀ a, Subtype (inner a) bound) ↔ Subtype (edge .bottom .top) bound := by
  constructor
  · intro all
    exact Common.subtype_trans inner_join.2 ((union_le_iff _ _ _).mpr ⟨all _,all _⟩)
  · intro upper a
    exact Common.subtype_trans
      (ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.bottom_subtype _)
        (CommonEffectTypeNormalisation.subtype_top _)) upper

/-- The rows of the upper arrow are not guessed. Its inner target input
requirement is vacuous because the source inner arrow has empty input row;
its inner outgoing row must actually be below empty. -/
theorem structured (ri ro si so di dr : Row) (r result domainArg domainRes : Ty) :
    (∀ a, Subtype (outerWith ri ro r a)
      (arrow (arrow domainArg di domainRes dr) si result so)) ↔
      Subtype (edge .bottom .top) domainArg ∧ Subtype domainRes .bottom ∧ rowLe dr Common.rowEmpty ∧
        rowLe si ri ∧ Subtype r result ∧ rowLe ro so := by
  constructor
  · intro all
    have h a := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp (all a)
    have dom a := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp (h a).1
    exact ⟨(inner_upper _).mp (fun a => (dom a).1), (dom .bottom).2.2.1, (dom .bottom).2.2.2,
      (h .bottom).2.1,(h .bottom).2.2.1,(h .bottom).2.2.2⟩
  · rintro ⟨d,e,rd,rin,rr,rout⟩ a
    apply (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    refine ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨(inner_upper _).mpr d a,
      Common.rowEmpty_le _,Common.subtype_trans e (CommonEffectTypeNormalisation.bottom_subtype _),rd⟩,
      rin,rr,rout⟩

open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)

variable {scopes : Nat} {α : Type}

/-- The six captured types/rows being compared are given as ordinary syntax.
No solver candidate or semantic predicate is introduced to the input. -/
structure Capture (α : Type) where
  incoming : RowTerm α
  outgoing : RowTerm α
  targetIncoming : RowTerm α
  targetOutgoing : RowTerm α
  domainIncoming : RowTerm α
  domainOutgoing : RowTerm α
  result : TyTerm α
  targetResult : TyTerm α
  domainArg : TyTerm α
  domainRes : TyTerm α

def Capture.sides (c : Capture α) : TyTerm (α ⊕ Fin 1) × TyTerm (α ⊕ Fin 1) :=
  let a : TyTerm (α ⊕ Fin 1) := .var (.inr 0)
  let m := TyTerm.arrow a .empty a .empty
  let d := TyTerm.arrow m .empty a .empty
  let left := TyTerm.arrow d (c.incoming.rename Sum.inl) (c.result.rename Sum.inl)
    (c.outgoing.rename Sum.inl)
  let targetDomain := TyTerm.arrow (c.domainArg.rename Sum.inl) (c.domainIncoming.rename Sum.inl)
    (c.domainRes.rename Sum.inl) (c.domainOutgoing.rename Sum.inl)
  let right := TyTerm.arrow targetDomain (c.targetIncoming.rename Sum.inl)
    (c.targetResult.rename Sum.inl) (c.targetOutgoing.rename Sum.inl)
  (left,right)

def Capture.original (c : Capture α) : Formula scopes α :=
  .forallTypes 1 (.core (.tyLe c.sides.1 c.sides.2))

def Capture.lower (c : Capture α) : Formula scopes α :=
  .and (.core (.tyLe (.arrow .bottom .empty .top .empty) c.domainArg))
    (.and (.core (.tyLe c.domainRes .bottom))
    (.and (.core (.rowLe c.domainOutgoing .empty))
    (.and (.core (.rowLe c.targetIncoming c.incoming))
    (.and (.core (.tyLe c.result c.targetResult))
      (.core (.rowLe c.outgoing c.targetOutgoing))))))

theorem Capture.lower_exact (c : Capture α) (e : α → Computation) :
    (c.lower (scopes := scopes)).Holds e ↔ (c.original (scopes := scopes)).Holds e := by
  have origin : (c.original (scopes := scopes)).Holds e ↔
      ∀ a : Ty, Subtype (outerWith (c.incoming.eval Common.model e) (c.outgoing.eval Common.model e)
        (c.result.eval Common.model e) a)
        (arrow (arrow (c.domainArg.eval Common.model e) (c.domainIncoming.eval Common.model e)
          (c.domainRes.eval Common.model e) (c.domainOutgoing.eval Common.model e))
          (c.targetIncoming.eval Common.model e) (c.targetResult.eval Common.model e)
          (c.targetOutgoing.eval Common.model e)) := by
    unfold Capture.original Capture.sides
    simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,
      TyTerm.eval_rename,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    exact ⟨fun h a => h (fun _ => a),fun h ls => h (ls 0)⟩
  exact (structured _ _ _ _ _ _ _ _ _ _).symm.trans origin.symm

end Yulang.I143.C679.StructuredUpper
