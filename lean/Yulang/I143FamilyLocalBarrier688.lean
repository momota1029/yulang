import Yulang.I143CrossDecoder688

/-! A family center cannot be replaced by an operation-local universal.
Keep the same resolved send body and alter only where the get result is
bound. The operation-local universal forces the captured argument below
bottom. This is an obstruction in the existing independent judgment, not
a new family interpretation or a solver modification. -/
namespace Yulang.I143.C688.FamilyLocalBarrier
open Yulang.I143.C687
open Common (Ty Row rowLe rowEmpty Subtype)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row residual_empty)
open Yulang.I142.C677 (Input Declarative)

def operation (key : Nat) : Declaration Empty :=
  ⟨1,key,[],.base .unit,.var (.inr 0)⟩
def signature (key : Nat) : SemanticSignature :=
  CommonEffectDeclarationInterpretation.interpret Empty.elim (operation key)

def input (key : Nat) : Input 1 :=
  ⟨[operation key],[],(FixedSend.input key (.base .int)).body⟩

def minimal (key : Nat) : Computation :=
  pure (Comp.arrow Common.model (pure .bottom) (.bottom,row key))

theorem same_ast (key : Nat) (A : Core.PresenceGeneration.TyTerm Empty) :
    (input key).body = (FixedSend.input key A).body := rfl

theorem request_lower (key : Nat) (Γ : List (Binding 1)) (out : Computation)
    (p : Typing [signature key] Γ FixedSend.action out) :
    Comp.le Common.model (.bottom,row key) out := by
  obtain ⟨s,h,_,_,_,_,r⟩ := (Typing.request_iff _ _ _ _ _).mp p
  obtain rfl := (Option.some.inj h).symm
  exact ⟨CommonEffectTypeNormalisation.bottom_subtype _,fun k found => r k (Or.inr (Or.inl found))⟩

theorem request_typed (key : Nat) (Γ : List (Binding 1)) :
    Typing [signature key] Γ FixedSend.action (.bottom,row key) := by
  refine .request (signature := signature key) (locals := fun _ => .bottom) (payloadRow := rowEmpty)
    rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  exact fun _ h => h.elim False.elim (fun y => y.elim id False.elim)

theorem arm_bounds (key : Nat) (arg : Ty) (X action out : Computation)
    (h : Typing [signature key] (FixedSend.armEnv arg X action) FixedSend.arm out) :
    Comp.le Common.model X (pure arg) ∧ Comp.le Common.model action out := by
  cases h with
  | app f x r =>
    have hF := (mono_var (i := 1) rfl).mp f
    have hX := (mono_var (i := 2) rfl).mp x
    have directions := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hF.1
    exact ⟨⟨Common.subtype_trans hX.1 directions.1,Common.rowLe_trans hX.2 directions.2.1⟩,
      ⟨Common.subtype_trans directions.2.2.1 r.1,
        fun p h => r.2 p (Or.inr (directions.2.2.2 p h))⟩⟩

theorem body_exact (key : Nat) (X out : Computation) :
    Typing [signature key] [.mono X] FixedSend.body out ↔
      Comp.le Common.model X (pure .bottom) ∧ Comp.le Common.model (.bottom,row key) out := by
  constructor
  · intro h
    change Typing [signature key] [.mono X] (.handler .all 0 FixedSend.action (.var 0) FixedSend.arm) out at h
    obtain ⟨s,hit,_,input,returned,source,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj hit).symm
    have src := request_lower key _ input source
    obtain ⟨result,typed,union,rows⟩ := arms (fun _ => .bottom)
    have k := arm_bounds key .bottom X input result typed
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp union).2
    exact ⟨k.1,⟨Common.subtype_trans src.1 (Common.subtype_trans k.2.1 right),
      fun p yes => rows p (Or.inr (Or.inr (k.2.2 p (src.2 p yes))))⟩⟩
  · rintro ⟨below,above⟩
    change Typing [signature key] [.mono X] (.handler .all 0 FixedSend.action (.var 0) FixedSend.arm) out
    refine .handler (signature := signature key) (input := (.bottom,row key)) (returned := pure .bottom)
      (operated := fun _ => (.bottom,row key)) rfl rfl (request_typed key _) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro ls
      let A := (signature key).output ls
      have use : Comp.le Common.model X (pure A) :=
        ⟨Common.subtype_trans below.1 (CommonEffectTypeNormalisation.bottom_subtype _),below.2⟩
      refine .app (a := pure A) (b := (.bottom,row key)) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.var rfl (.mono use)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p inc
      rcases inc with clear | pure | actual
      · exact False.elim (residual_empty key p clear)
      · exact False.elim pure
      · exact above.2 p actual

theorem source_exact (key : Nat) (out : Computation) :
    Declarative (input key) out ↔ Comp.le Common.model (minimal key) out := by
  change Typing [signature key] [] FixedSend.lambda out ↔ _
  constructor
  · intro h
    cases h with
    | lam typed ends =>
      have b := (body_exact key _ _).mp typed
      have p := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨b.1.1,b.1.2,b.2.1,b.2.2⟩
      exact ⟨Common.subtype_trans p ends.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam (a := pure .bottom) (b := (.bottom,row key))
      ((body_exact key _ _).mpr ⟨comp_refl _,comp_refl _⟩) h

theorem fixed_answer_lost (key : Nat) (A : Ty) (nonbottom : ¬ Subtype A .bottom) :
    ¬ Declarative (input key) (FixedSend.minimum key A) := by
  intro h
  have b := (source_exact key _).mp h
  exact nonbottom (((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp b.1).1)

theorem int_lost (key : Nat) : ¬ Declarative (input key) (FixedSend.minimum key (.base .int)) := by
  apply fixed_answer_lost
  intro h
  have b := (MixedFamilyLimits.bottom_test (.base .int)).mp h
  contradiction

theorem same_source_int_survives_fixed (key : Nat) :
    Declarative (FixedSend.input key (.base .int)) (FixedSend.minimum key (.base .int)) :=
  (FixedSend.authored key _ _).mpr (comp_refl _)

end Yulang.I143.C688.FamilyLocalBarrier

namespace Yulang.I143.C688.FamilyLocalBarrier
open Yulang.I143.C687
open Common (Ty Subtype)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Declarative)

theorem fixed_cannot_reproduce_local_minimum (key : Nat) (A : Ty)
    (nonbottom : ¬ Subtype A .bottom) :
    ¬ CommonEffectRecursiveSource.Typing [FixedSend.sig key A] [] FixedSend.lambda (minimal key) := by
  intro h
  have rel := (FixedSend.semantic_minimum key A _).mp h
  exact nonbottom ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp rel.1).2.2.1

theorem int_models_incomparable (key : Nat) :
    ¬ Declarative (input key) (FixedSend.minimum key (.base .int)) ∧
      ¬ Declarative (FixedSend.input key (.base .int)) (minimal key) := by
  refine ⟨int_lost key,?_⟩
  intro h
  apply fixed_cannot_reproduce_local_minimum key (.base .int) ?_ h
  intro no
  have b := (MixedFamilyLimits.bottom_test (.base .int)).mp no
  contradiction

end Yulang.I143.C688.FamilyLocalBarrier
