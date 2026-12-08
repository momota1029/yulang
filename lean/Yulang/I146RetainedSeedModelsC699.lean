import Yulang.I146RetainedSeedRunnerC699

/-! Only one valuation for the retained input of the inner lambda.
It is used contravariantly in both the source's inner arrow and the
requirement passed back to the captured callee. -/
namespace Yulang.I146.C699.Local.Seed

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (conjunction CallArrows finite_local_call_saturation)
open Yulang.I146.C699.Local (resPair resPair_mono u outerDependent)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty)

def needs (x p q : Computation) := [(x,p),(u,q)]

def returned (x p q : Computation) (r : Common.Row) : Computation :=
  resPair (fnValue x (evalRows r p) rowEmpty) (evalRows r q)

def completion (x p q : Computation) (r : Common.Row) : Computation :=
  fnValue (conjunction (CallArrows (needs x p q)),r) (returned x p q r) rowEmpty

theorem retained_lambda_floor (f : Computation) (Γ : List (Binding s)) (out : Computation) :
    Typing [] (.mono f::Γ) (.lam (.app (.var 1) (.var 0))) out ↔
      ∃ x p, Common.Subtype f.1 (Comp.arrow Common.model x p) ∧
        Comp.le Common.model (fnValue x (evalRows f.2 p) rowEmpty) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨x,r,h,upper⟩
    obtain ⟨p,call,floor⟩ := (exact_call_shape (fun _ => mono_var (v := f) (i := 1) rfl)
      (fun _ => mono_var (v := x) (i := 0) rfl) r).mp h
    exact ⟨x,p,call,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨comp_refl _,floor,Common.rowLe_refl _⟩) upper⟩
  · rintro ⟨x,p,call,floor⟩
    refine ⟨x,evalRows f.2 p,?_,floor⟩
    exact (exact_call_shape (fun _ => mono_var (v := f) (i := 1) rfl)
      (fun _ => mono_var (v := x) (i := 0) rfl) _).mpr ⟨p,call,comp_refl _⟩

theorem retained_pair_obligations {s : Nat} (f out : Computation) :
    Typing (scopes := s) [] [.mono f]
      (.pair (.lam (.app (.var 1) (.var 0))) (.app (.var 0) (.lit .unit))) out ↔
      ∃ x p q, (∀ arrow ∈ CallArrows (needs x p q), Common.Subtype f.1 arrow) ∧
        Comp.le Common.model (returned x p q f.2) out := by
  rw [Typing.pair_iff]
  constructor
  · rintro ⟨l,r,tL,tR,upper⟩
    obtain ⟨x,p,cL,fL⟩ := (retained_lambda_floor f [] l).mp tL
    obtain ⟨q,cR,fR⟩ := (exact_call_shape (fun _ => mono_var (v := f) (i := 0) rfl)
      (fun _ => Typing.lit_iff _ _ _ _) r).mp tR
    refine ⟨x,p,q,?_,le_trans _ _ _ (resPair_mono fL fR) upper⟩
    intro a occurs
    change a ∈ [Comp.arrow Common.model x p,Comp.arrow Common.model u q] at occurs
    rcases List.mem_cons.mp occurs with same|after
    · exact same.symm ▸ cL
    · exact (List.mem_singleton.mp after).symm ▸ cR
  · rintro ⟨x,p,q,allArrows,upper⟩
    refine ⟨fnValue x (evalRows f.2 p) rowEmpty,evalRows f.2 q,?_,?_,upper⟩
    · exact (retained_lambda_floor f [] _).mpr ⟨x,p,allArrows _ List.mem_cons_self,comp_refl _⟩
    · exact (exact_call_shape (fun _ => mono_var (v := f) (i := 0) rfl)
        (fun _ => Typing.lit_iff _ _ _ _) _).mpr
        ⟨q,allArrows _ (List.mem_cons_of_mem _ List.mem_cons_self),comp_refl _⟩

theorem retained_capture_source_all (out : Computation) :
    Declarative outerDependent out ↔ ∃ x p q r,
      Comp.le Common.model (completion x p q r) out := by
  change Typing [] [] (.lam (.pair (.lam (.app (.var 1) (.var 0))) (.app (.var 0) (.lit .unit)))) out ↔ _
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨f,g,tp,upper⟩
    obtain ⟨x,p,q,arrows,floor⟩ := (retained_pair_obligations f g).mp tp
    let params := (x,p,q)
    let read (k : Computation × Computation × Computation) (r : Common.Row) :=
      returned k.1 k.2.1 k.2.2 r
    obtain ⟨k,r,h⟩ :=
      (finite_local_call_saturation (fun k : Computation × Computation × Computation => needs k.1 k.2.1 k.2.2)
        read out).mp
        ⟨params,f,arrows,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
          ⟨comp_refl _,floor,Common.rowLe_refl _⟩) upper⟩
    exact ⟨k.1,k.2.1,k.2.2,r,h⟩
  · rintro ⟨x,p,q,r,floor⟩
    let read (k : Computation × Computation × Computation) (e : Common.Row) :=
      returned k.1 k.2.1 k.2.2 e
    obtain ⟨k,f,arrows,extra⟩ :=
      (finite_local_call_saturation (fun k : Computation × Computation × Computation => needs k.1 k.2.1 k.2.2)
        read out).mpr ⟨(x,p,q),r,floor⟩
    exact ⟨f,read k f.2,(retained_pair_obligations f _).mpr ⟨k.1,k.2.1,k.2.2,arrows,comp_refl _⟩,extra⟩

end Yulang.I146.C699.Local.Seed
