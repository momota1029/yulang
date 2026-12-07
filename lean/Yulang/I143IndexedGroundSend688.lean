import Yulang.I143FiniteGroundFamilies688

/-! The checked finite family table is consumed by real request/handler
indices in the existing resolved core. The proof uses that lookup, not
the accidental source index zero or a fabricated alternative. -/
namespace Yulang.I143.C688.IndexedGroundSend
open Yulang.I143.C687
open FiniteGroundFamilies (Class groundDeclarations resolve resolve_exact groundInput value specialise)
open Common (Ty Row rowLe rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row residual_empty)
open Yulang.I142.C677 (Declarative infer)

def action (i : Nat) : Expr 1 := .request i (.lit .unit)
def body (i : Nat) : Expr 1 := .handler .all i (action i) (.var 0) FixedSend.arm
def lambda (i : Nat) : Expr 1 := .lam (body i)

theorem action_lower (S : List SemanticSignature) (i key : Nat) (A : Ty)
    (hit : S[i]? = some (FixedSend.sig key A)) (G : List (Binding 1)) (out : Computation)
    (h : Typing S G (action i) out) :
    Comp.le Common.model (FixedSend.requested key A) out := by
  obtain ⟨signed,found,locals,_,_,sub,rows⟩ := (Typing.request_iff _ _ _ _ _).mp h
  obtain rfl := Option.some.inj (found.symm.trans hit)
  exact ⟨sub,fun t p => rows t (Or.inr (Or.inl p))⟩

theorem action_typed (S : List SemanticSignature) (i key : Nat) (A : Ty) (G : List (Binding 1))
    (hit : S[i]? = some (FixedSend.sig key A)) :
    Typing S G (action i) (FixedSend.requested key A) := by
  refine .request (signature := FixedSend.sig key A) (locals := fun _ => .top)
    (payloadRow := rowEmpty) hit (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  exact fun _ h => h.elim False.elim (fun q => q.elim id False.elim)

theorem arm_bounds (S : List SemanticSignature) (A : Ty) (X act out : Computation)
    (h : Typing S (FixedSend.armEnv A X act) FixedSend.arm out) :
    Comp.le Common.model X (pure A) ∧ Comp.le Common.model act out := by
  cases h with
  | app f v r =>
    have hF := (mono_var (i := 1) rfl).mp f
    have hX := (mono_var (i := 2) rfl).mp v
    have directions := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hF.1
    exact ⟨⟨Common.subtype_trans hX.1 directions.1,Common.rowLe_trans hX.2 directions.2.1⟩,
      ⟨Common.subtype_trans directions.2.2.1 r.1,
        fun p input => r.2 p (Or.inr (directions.2.2.2 p input))⟩⟩

theorem body_exact (S : List SemanticSignature) (i key : Nat) (A : Ty)
    (hit : S[i]? = some (FixedSend.sig key A)) (X out : Computation) :
    Typing S [.mono X] (body i) out ↔
      Comp.le Common.model X (pure A) ∧ Comp.le Common.model (FixedSend.requested key A) out := by
  constructor
  · intro h
    change Typing S [.mono X] (.handler .all i (action i) (.var 0) FixedSend.arm) out at h
    obtain ⟨s,hit',_,input,returned,act,ret,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := Option.some.inj (hit'.symm.trans hit)
    have base := action_lower S i key A hit _ input act
    obtain ⟨armResult,applied,upper,rows⟩ := arms (fun _ => .top)
    have constraints := arm_bounds S A X input armResult applied
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2
    exact ⟨constraints.1,⟨Common.subtype_trans base.1 (Common.subtype_trans constraints.2.1 right),
      fun p seen => rows p (Or.inr (Or.inr (constraints.2.2 p (base.2 p seen))))⟩⟩
  · rintro ⟨canCall,above⟩
    change Typing S [.mono X] (.handler .all i (action i) (.var 0) FixedSend.arm) out
    refine .handler (signature := FixedSend.sig key A) (input := FixedSend.requested key A)
      (returned := pure A) (operated := fun _ => FixedSend.requested key A) hit rfl
      (action_typed S i key A _ hit) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro _
      refine .app (a := pure A) (b := FixedSend.requested key A) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.var rfl (.mono canCall)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p h
      rcases h with res | ret | op
      · exact False.elim (residual_empty key p res)
      · exact False.elim ret
      · exact above.2 p op

theorem lambda_exact (S : List SemanticSignature) (i key : Nat) (A : Ty)
    (hit : S[i]? = some (FixedSend.sig key A)) (out : Computation) :
    Typing S [] (lambda i) out ↔ Comp.le Common.model (FixedSend.minimum key A) out := by
  constructor
  · intro h
    cases h with
    | lam applied ends =>
      have bound := (body_exact S i key A hit _ _).mp applied
      have v := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨bound.1.1,bound.1.2,bound.2.1,bound.2.2⟩
      exact ⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam ((body_exact S i key A hit _ _).mpr ⟨comp_refl _,comp_refl _⟩) h

theorem closed_input_exact (e : Fin n → Yulang.Inference.Base) (refs : List (SymbolicCenter.Ref n))
    (live : SymbolicCenter.Ref n) (hit : live ∈ refs) (out : Computation) :
    Declarative (groundInput e refs live) out ↔
      Comp.le Common.model (FixedSend.minimum (specialise e live).key (value e live.center)) out := by
  change Typing ((groundDeclarations e refs).map (CommonEffectDeclarationInterpretation.interpret Empty.elim))
    [] (lambda (resolve e refs live)) out ↔ _
  have found : getElem? ((groundDeclarations e refs).map (CommonEffectDeclarationInterpretation.interpret Empty.elim))
      (resolve e refs live) = some (FixedSend.sig (specialise e live).key (value e live.center)) := by
    rw [List.getElem?_map,resolve_exact e refs live hit]
    change some (CommonEffectDeclarationInterpretation.interpret Empty.elim
      (FixedSend.operation (specialise e live).key (.base (e live.center)))) = _
    rw [FixedSend.interpret]
    rfl
  exact lambda_exact _ _ _ _ found out

theorem actual_alternative (e : Fin n → Yulang.Inference.Base) (refs : List (SymbolicCenter.Ref n))
    (live : SymbolicCenter.Ref n) (hit : live ∈ refs)
    (cert : DirectReceipt.checked (groundInput e refs live) = true) :
    PipelineImage.Image (infer (groundInput e refs live))
      (FixedSend.minimum (specialise e live).key (value e live.center)) := by
  exact DirectReceipt.readback _ (FiniteGroundFamilies.ground_admissible e refs live) cert _
    ((closed_input_exact e refs live hit _).mpr (comp_refl _))

end Yulang.I143.C688.IndexedGroundSend
