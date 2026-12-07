import Yulang.I143SymbolicFamilyRows688

/-! One checked source recipe generalizes its center through both values
and the signed latent effect. The numeric view is only a singleton
projection of the family-aware offer, not a fixed coding of all valuations. -/
namespace Yulang.I143.C688.SymbolicSendEffect
open Yulang.I143.C687
open SymbolicSend (Scheme Source Judgement)
open SymbolicCenter (GroundMatch)
open SymbolicFamilyRows (Occ Ground GroundRow Rel image instantiate)
open Common (Ty)

structure Offer where
  accepts : Ty
  result : Ty
  effect : Ground
  immediate : GroundRow

def occurrence (S : Scheme n) : Occ n := ⟨S.request,[0]⟩

def offer (S : Scheme n) (valuation : Fin n → Ty) : Offer :=
  ⟨valuation S.request.center,valuation S.request.center,
    instantiate valuation (occurrence S),fun _ => False⟩

def Offer.latent (o : Offer) : GroundRow := fun requested => Rel o.effect requested

def Offer.numeric (o : Offer) : CommonEffectRequestGeneration.Computation :=
  C679.LetEta.pure (Core.PresenceGeneration.Comp.arrow Common.model
    (C679.LetEta.pure o.accepts) (o.result,C680.FreeAxisFamily.row o.effect.declaration))

theorem numeric_instance (S : Scheme n) (e : Fin n → Ty) :
    (offer S e).numeric = SymbolicSend.instanceTy S e := rfl

theorem one_center (S : Scheme n) (e : Fin n → Ty) :
    (offer S e).effect.parameter = (offer S e).accepts ∧
    (offer S e).effect.parameter = (offer S e).result ∧
    (offer S e).effect.weight = [0] ∧
    (offer S e).effect.declaration = S.request.declaration := ⟨rfl,rfl,rfl,rfl⟩

theorem latent_exact (S : Scheme n) (e : Fin n → Ty) (h : Ground) :
    (offer S e).latent h ↔ image e (fun x => x = occurrence S) h := by
  constructor
  · intro same
    exact ⟨occurrence S,rfl,same⟩
  · rintro ⟨x,rfl,same⟩
    exact same

theorem no_immediate (S : Scheme n) (e : Fin n → Ty) :
    ∀ q, ¬ (offer S e).immediate q := by
  intro q h
  exact h

theorem source_model_checked (s : Source n) (S : Scheme n) (receipt : SymbolicSend.compile s = some S)
    (e : Fin n → Ty) (r : CommonEffectRequestGeneration.Computation) :
    Judgement s e r ↔ Core.PresenceGeneration.Comp.le Common.model (offer S e).numeric r := by
  rw [numeric_instance]
  exact SymbolicSend.actual_body_model s S receipt e r

theorem capture_reindex_with_fresh_locals (S : Scheme n) (e : Fin n → Ty) (later : Fin m → Ty) :
    let T : Scheme (n + m) := ⟨SymbolicCenter.rename (Fin.castAdd m) S.request,S.source⟩
    offer T (SymbolicCenter.extend e later) = offer S e := by
  dsimp only
  unfold offer occurrence instantiate
  have same := SymbolicCenter.capture_kept e later S.request
  simp only [SymbolicCenter.rename] at same ⊢
  rw [same]

open Yulang.I142.C677 (Input Declarative infer)
open Core.PresenceGeneration (TyTerm Comp)
open CommonEffectRequestGeneration (Computation)

def groundInput (S : Scheme n) (A : TyTerm Empty) : Input 1 := FixedSend.input S.request.declaration A

theorem projection_declares_exact_result (S : Scheme n) (e : Fin n → Ty) (A : TyTerm Empty)
    (atCenter : A.eval Common.model Empty.elim = e S.request.center) (c : Computation) :
    Declarative (groundInput S A) c ↔ Comp.le Common.model (offer S e).numeric c := by
  rw [numeric_instance]
  unfold groundInput SymbolicSend.instanceTy
  rw [← atCenter]
  exact FixedSend.authored _ _ _

theorem actual_ground_alternative (S : Scheme n) (e : Fin n → Ty) (A : TyTerm Empty)
    (atCenter : A.eval Common.model Empty.elim = e S.request.center)
    (ad : (groundInput S A).Admissible) (cert : DirectReceipt.checked (groundInput S A) = true) :
    PipelineImage.Image (infer (groundInput S A)) (offer S e).numeric :=
  DirectReceipt.readback _ ad cert _ ((projection_declares_exact_result S e A atCenter _).mpr
    (C679.LetEta.comp_refl _))

theorem actual_ground_principal (S : Scheme n) (e : Fin n → Ty) (A : TyTerm Empty)
    (atCenter : A.eval Common.model Empty.elim = e S.request.center)
    (ad : (groundInput S A).Admissible) (cert : DirectReceipt.checked (groundInput S A) = true) :
    ∃ a ∈ (infer (groundInput S A)).alternatives, ∃ (r : a.RParameters) (v : a.VParameters),
      (∀ out, Declarative (groundInput S A) out ↔ Comp.le Common.model (a.instantiate r v) out) := by
  obtain ⟨a,mem,r,v,eq⟩ := actual_ground_alternative S e A atCenter ad cert
  refine ⟨a,mem,r,v,fun out => (projection_declares_exact_result S e A atCenter out).trans ?_⟩
  exact ⟨fun h => Subsumption.comp_trans ⟨eq.1.1,eq.2.1⟩ h,
    fun h => Subsumption.comp_trans ⟨eq.1.2,eq.2.2⟩ h⟩

end Yulang.I143.C688.SymbolicSendEffect
