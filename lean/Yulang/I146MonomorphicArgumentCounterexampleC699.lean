import Yulang.I146GroundScopeControlsC699
import Yulang.CommonRigidHeadInspection

/-! Early internal C699 closure beta specialization was not in general
sound: a lambda parameter binds one type, not a fresh polymorphic
instance at every expression use. Keep the actual executable failure. -/
namespace Yulang.I146.C699.Local.Monomorphic

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port)
open Yulang.I146.C699.Local (correlatedDisplay correlatedDraft)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C687.Subsumption (typing)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty)

def scalar (base : Inference.Base) : Computation := (.base base,rowEmpty)
def ident : Resolved 1 := .lam (.var 0)
def twiceBody : Resolved 1 := .pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool))
def twice : Resolved 1 := .lam twiceBody
def bad : Input 1 := ⟨[],[],.lam (.pair (.app twice ident) (.app (.var 0) (.lit .unit)))⟩

def invalidResult : Draft 1 :=
  let result : Name (Port 1) := .param (.site 0)
  let cap : Name (Port 1) := .param .argument
  let pair : TyTerm (Name (Port 1)) := .pair (.base .int) (.base .bool)
  let domain : TyTerm (Name (Port 1)) := .inter (.arrow (.base .unit) .empty (.var result) (.var result)) .top
  ⟨[],.pure (.arrow domain (.var cap) (.pair pair (.var result)) (.join (.var cap) (.var result)))⟩

theorem passes_old_candidate :
    Yulang.I145.C696.Structural.CandidateF (Program.ground (n := 1) bad) := by decide +kernel

theorem unsound_beta_actual_draft :
    correlatedDraft (Program.ground (n := 1) bad) = some invalidResult := rfl

theorem call_uses_bound {Γ : List (Binding 1)} {x : Computation} {b : Inference.Base}
    {a : Computation} (t : Typing [] (.mono x :: Γ) (.app (.var 0) (.lit b)) a) :
    ∃ r, Common.Subtype x.1 (Comp.arrow Common.model (scalar b) r) ∧ Common.Subtype r.1 a.1 := by
  obtain ⟨r,f,h⟩ := (exact_call_shape (S := []) (Γ := .mono x :: Γ) (f := .var 0) (x := .lit b)
    (F := x) (X := scalar b) (fun _ => mono_var rfl) (fun o => Typing.lit_iff _ _ _ o) _).mp t
  exact ⟨r,f,h.1⟩

theorem identity_cannot_supply_both (Γ : List (Binding 1)) (f li lb : Computation)
    (mono : Typing [] Γ ident.embed f)
    (i : Common.Subtype f.1 (Comp.arrow Common.model (scalar .int) li))
    (b : Common.Subtype f.1 (Comp.arrow Common.model (scalar .bool) lb))
    (resultInt : Common.Subtype li.1 (.base .int)) : False := by
  change Typing [] Γ (.lam (.var 0)) f at mono
  obtain ⟨domain,result,body,above⟩ := (Typing.lam_iff _ _ _ _).mp mono
  have lower := (mono_var rfl).mp body
  have intForce :
      Comp.le Common.model (fnValue domain result rowEmpty) (fnValue (scalar .int) li f.2) :=
    le_trans _ _ _ above ⟨i,Common.rowLe_refl _⟩
  have boolForce :
      Comp.le Common.model (fnValue domain result rowEmpty) (fnValue (scalar .bool) lb f.2) :=
    le_trans _ _ _ above ⟨b,Common.rowLe_refl _⟩
  have intBounds := (arrow_le _ _ _ _ _ _).mp intForce
  have boolBounds := (arrow_le _ _ _ _ _ _).mp boolForce
  have impossible : Common.Subtype (.base .bool) (.base .int) :=
    Common.subtype_trans boolBounds.1.1
      (Common.subtype_trans lower.1 (Common.subtype_trans intBounds.2.1.1 resultInt))
  cases (CommonRigidHeadInspection.base_iff _ _).mp impossible

theorem bad_left_cannot_match_pair (Γ : List (Binding 1)) (out : Computation)
    (ty : Typing [] Γ (.app twice.embed ident.embed) out)
    (shape : Common.Subtype out.1 (Common.pair (.base .int) (.base .bool))) : False := by
  obtain ⟨a,b,fx,fn,id,after⟩ := (Typing.app_iff _ _ _ _ _).mp ty
  change Typing [] Γ (.lam twiceBody.embed) (fnValue a b fx) at fn
  obtain ⟨f,p,body,func⟩ := (Typing.lam_iff _ _ _ _).mp fn
  have wide := (arrow_le _ _ _ _ _ _).mp func
  have single := typing id wide.1
  change Typing [] (.mono f :: Γ)
    (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool))) p at body
  obtain ⟨left,right,L,R,product⟩ := (Typing.pair_iff _ _ _ _ _).mp body
  have pairBound : Common.Subtype (Common.pair left.1 right.1) (Common.pair (.base .int) (.base .bool)) :=
    Common.subtype_trans product.1 (Common.subtype_trans wide.2.1.1 (Common.subtype_trans after.1 shape))
  have components := (Common.common_pair_iff _ _ _ _).mp pairBound
  obtain ⟨r₁,bound₁,intResult⟩ := call_uses_bound L
  obtain ⟨r₂,bound₂,_⟩ := call_uses_bound R
  exact identity_cannot_supply_both Γ f r₁ r₂ single bound₁ bound₂ (Common.subtype_trans intResult components.1)

theorem invalid_generated_outcome_has_no_type (ρ : Port 1 → Computation) :
    ¬ Declarative bad (invalidResult.code.eval Common.model (decode 1 ρ)) := by
  intro typed
  let result := ρ (.site 0)
  let cap := ρ .argument
  let f : Computation := (.inter (Comp.arrow Common.model (scalar .unit) result) .top,cap.2)
  let returned : Computation := (Common.pair (Common.pair (.base .int) (.base .bool)) result.1,
    Common.rowJoin cap.2 result.2)
  change Typing [] [] (.lam (.pair (.app twice.embed ident.embed) (.app (.var 0) (.lit .unit))))
    (fnValue f returned rowEmpty) at typed
  obtain ⟨d,r,b,wide⟩ := (Typing.lam_iff _ _ _ _).mp typed
  obtain ⟨x,y,left,_,below⟩ := (Typing.pair_iff _ _ _ _ _).mp b
  have wideR := (arrow_le _ _ _ _ _ _).mp wide
  have pairBound : Common.Subtype (Common.pair x.1 y.1) returned.1 :=
     Common.subtype_trans below.1 wideR.2.1.1
  exact bad_left_cannot_match_pair [.mono d] x left ((Common.common_pair_iff _ _ _ _).mp pairBound |>.1)

theorem actual_checked_candidate_was_unsound :
    ∃ rd : Readback (Port 1), correlatedDisplay (Program.ground (n := 1) bad) = some rd ∧
      ∃ ρ out, rd.Up 1 ρ out ∧ ¬ Declarative bad out := by
  have h : ∃ z, checked invalidResult.allowed invalidResult.code = some z := ⟨_,rfl⟩
  obtain ⟨rd,okay⟩ := h
  let ρ : Port 1 → Computation := fun _ => scalar .unit
  refine ⟨rd,by simp [correlatedDisplay,unsound_beta_actual_draft,okay],
    ρ,invalidResult.code.eval Common.model (decode 1 ρ),
    ((checked_contract _ _ _ okay).2.2 _ _ _).mpr (comp_refl _),invalid_generated_outcome_has_no_type ρ⟩

end Yulang.I146.C699.Local.Monomorphic
