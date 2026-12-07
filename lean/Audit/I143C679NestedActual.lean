import Yulang.I143CombinedResume679
import Yulang.I143NoFiniteProbes679

/-! Real resolved AST realizing the finite-probe obstruction. The action
returns unit after its request, while the operation arm returns k without
running it. The handled head is latent in k and absent immediately. -/
namespace Yulang.I143.C679.NestedActual

open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp TyTerm)
open LetEta (pure comp_refl)
open NoFiniteProbes (varying outerWith)

private def t : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
private def ar (a b : TyTerm (Empty ⊕ Fin 1)) : TyTerm (Empty ⊕ Fin 1) :=
  .arrow a .empty b .empty
def related : Declaration Empty := ⟨1,31,[],t,ar (ar t t) t⟩
def source : Input 1 :=
  ⟨[related],[],.handler .all 0
    (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)⟩

private def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim related
private def row : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def unitTy : Common.Ty := .base .unit
private def boolTy : Common.Ty := .base .bool
private def actual : Computation := (unitTy,row)
private def kt (a : Common.Ty) : Common.Ty :=
  outerWith Common.rowEmpty row unitTy a

#guard (infer source).residual.isSome
#guard (Combined.resume source).residual.isSome
#guard (Combined.resume source).alternatives.isEmpty

private theorem action_lower (c : Computation)
    (typed : Typing [sig] ([] : List (Binding 1)) (.letE (.request 0 (.lit .bool)) (.lit .unit)) c) :
    Comp.le Common.model actual c := by
  cases typed with
  | letValue hv _ _ => cases hv
  | letComputed request body out =>
    cases body with
    | lit lit =>
      refine ⟨Common.subtype_trans lit.1 out.1,?_⟩
      intro o mark
      cases request with
      | request found payload below effect =>
        obtain rfl := (Option.some.inj found).symm
        exact out.2 o (Or.inl (effect o (Or.inr (Or.inl mark))))

private theorem action_typed :
    Typing [sig] ([] : List (Binding 1)) (.letE (.request 0 (.lit .bool)) (.lit .unit)) actual := by
  refine .letComputed (a := (varying boolTy,row)) (b := pure unitTy) ?_ (.lit (comp_refl _)) ?_
  · refine .request (signature := sig) (locals := fun _ => boolTy) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
    intro o mark
    exact mark.elim False.elim (fun h => h.elim id False.elim)
  · exact ⟨Common.subtype_refl _,fun _ h => h.elim id False.elim⟩

private def ret : Common.Ty := Common.arrow .top Common.rowEmpty unitTy row

private theorem ret_below (a : Common.Ty) : Common.Subtype ret (kt a) :=
  Yulang.I143.C679.ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.subtype_top _)
    (Common.subtype_refl _)

private theorem returned_typed :
    Typing (scopes := 1) [sig] [.mono (pure actual.1)] (.lam (.lit .unit)) (pure ret) :=
  .lam (a := pure .top) (b := (unitTy,row))
    (.lit ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩) (comp_refl _)

private theorem residual_empty (o : Common.Occurrence)
    (h : CommonSignedRows.commonResidual [31] row o) : False := by
  obtain ⟨src,member,same⟩ := h.1
  have raw : src = Directed.raw 31 := by
    simpa [row,CommonSignedRows.commonAlgebra,CommonSignedRows.embedRow] using member
  subst src
  rw [← same] at h
  exact h.2 ((CommonSignedRows.encode_capturable_iff _ _).mpr
    ⟨List.mem_cons_self,fun _ => rfl⟩)

/-- The exact obstruction is in the independent typing of this whole AST:
the result's value must upper-bound every actual continuation type. The
immediate row imposes no extra restriction; k carries the latent head. -/
theorem declarative_exact (out : Computation) :
    Declarative source out ↔ ∀ a : Common.Ty, Common.Subtype (kt a) out.1 := by
  change Typing [sig] ([] : List (Binding 1)) (.handler .all 0
    (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)) out ↔ _
  constructor
  · intro h a
    obtain ⟨signature,found,_,act,ret,actTyped,_,arms⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj found).symm
    have hc := action_lower act actTyped
    let ls : Fin sig.locals → Common.Ty := fun _ => a
    obtain ⟨c,typed,upper,_⟩ := arms ls
    have below := (PurePairLet.mono_var (i := 1) rfl).mp typed
    have k : Common.Subtype (kt a)
        (Comp.arrow Common.model (pure (sig.output ls)) act) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,hc.1,hc.2⟩
    exact Common.subtype_trans k (Common.subtype_trans below.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2)
  · intro every
    let op (ls : Fin sig.locals → Common.Ty) := pure (kt (ls ⟨0,by decide⟩))
    refine .handler (signature := sig) (operated := op) rfl rfl action_typed returned_typed ?_ ?_ ?_
    · intro ls
      exact .var rfl (.mono (comp_refl _))
    · intro ls
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_trans (ret_below (ls ⟨0,by decide⟩)) (every (ls ⟨0,by decide⟩)), every (ls ⟨0,by decide⟩)⟩
    · intro ls o mark
      rcases mark with closed | returned | operated
      · exact False.elim (residual_empty o closed)
      · exact returned.elim
      · exact operated.elim

theorem source_typed : Declarative source (.top,Common.rowEmpty) :=
  (declarative_exact _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

theorem finite_arm_check_is_insufficient (first : Common.Ty) (more : List Common.Ty) :
    ∃ out : Computation, (∀ a ∈ first :: more, Common.Subtype (kt a) out.1) ∧
      ¬ Declarative source out := by
  obtain ⟨bound,accept,l,fail⟩ := NoFiniteProbes.no_fixed_finite_sample_with
    Common.rowEmpty row unitTy first more
  refine ⟨(bound,Common.rowEmpty),accept,?_⟩
  intro h
  exact fail ((declarative_exact _).mp h (NoFiniteProbes.tagged l))

end Yulang.I143.C679.NestedActual

#print axioms Yulang.I143.C679.NoFiniteProbes.inner_rank_forces_tag
#print axioms Yulang.I143.C679.NoFiniteProbes.not_lower_envelope
#print axioms Yulang.I143.C679.NoFiniteProbes.no_fixed_finite_sample_with
#print axioms Yulang.I143.C679.NestedActual.declarative_exact
#print axioms Yulang.I143.C679.NestedActual.source_typed
#print axioms Yulang.I143.C679.NestedActual.finite_arm_check_is_insufficient
