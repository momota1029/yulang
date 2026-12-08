import Yulang.I146CovariantSeedRunnerC699

/-! Source-side derivation for a retained lambda which both invokes
its own argument and passes that same argument back to the capture. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (conjunction CallArrows finite_local_call_saturation)
open Yulang.I146.C699.Local (resPair resPair_mono u)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty)
open Transport

def usedAndPassed : Input 1 := ⟨[],[],.lam
  (.pair (.lam (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.var 0))))
    (.app (.var 0) (.lit .unit)))⟩

def localResult (x p q : Computation) (r : Common.Row) :=
  resPair (evalRows x.2 p) (evalRows r q)

def localArrow (x p q : Computation) (r : Common.Row) :=
  fnValue x (localResult x p q r) rowEmpty

def localClampedArrow (raw p q : Computation) (r : Common.Row) :=
  localArrow (clamp raw [(u,p)]) p q r

def resultView (raw p q t : Computation) (r : Common.Row) :=
  resPair (localClampedArrow raw p q r) (evalRows r t)

def outerUses (raw q t : Computation) := [(raw,q),(u,t)]

def entire (raw p q t : Computation) (r : Common.Row) :=
  fnValue (conjunction (CallArrows (outerUses raw q t)),r) (resultView raw p q t r) rowEmpty

theorem inner_body_obligations {s : Nat} (f x out : Computation) :
    Typing (scopes := s) [] [.mono x,.mono f]
      (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.var 0))) out ↔
    ∃ p q, Common.Subtype x.1 (Comp.arrow Common.model u p) ∧
      Common.Subtype f.1 (Comp.arrow Common.model x q) ∧
      Comp.le Common.model (localResult x p q f.2) out := by
  rw [Typing.pair_iff]
  constructor
  · rintro ⟨l,r,a,b,up⟩
    obtain ⟨p,xFits,left⟩ := (exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl)
      (fun o => Typing.lit_iff _ _ _ o) l).mp a
    obtain ⟨q,fFits,right⟩ := (exact_call_shape (fun _ => mono_var (v := f) (i := 1) rfl)
      (fun _ => mono_var (v := x) (i := 0) rfl) r).mp b
    exact ⟨p,q,xFits,fFits,le_trans _ _ _ (resPair_mono left right) up⟩
  · rintro ⟨p,q,xFits,fFits,up⟩
    refine ⟨evalRows x.2 p,evalRows f.2 q,?_,?_,up⟩
    · exact (exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl)
        (fun o => Typing.lit_iff _ _ _ o) _).mpr ⟨p,xFits,comp_refl _⟩
    · exact (exact_call_shape (fun _ => mono_var (v := f) (i := 1) rfl)
        (fun _ => mono_var (v := x) (i := 0) rfl) _).mpr ⟨q,fFits,comp_refl _⟩

theorem local_clamped_arrow_obligations {s : Nat} (f out : Computation) :
    Typing (scopes := s) [] [.mono f]
      (.lam (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.var 0)))) out ↔
    ∃ raw p q, Common.Subtype f.1 (Comp.arrow Common.model raw q) ∧
      Comp.le Common.model (localClampedArrow raw p q f.2) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨x,body,hasBody,up⟩
    obtain ⟨p,q,xFits,fFits,result⟩ := (inner_body_obligations f x body).mp hasBody
    have fit : FitsLocal x [(u,p)] := by
      intro ty belongs
      exact (List.mem_singleton.mp belongs).symm ▸ xFits
    have dst : Comp.le Common.model (localClampedArrow x p q f.2) (fnValue x body rowEmpty) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨raw_le_clamp_of_calls x [(u,p)] fit,result,Common.rowLe_refl _⟩
    exact ⟨x,p,q,fFits,le_trans _ _ _ dst up⟩
  · rintro ⟨raw,p,q,fFits,up⟩
    let x := clamp raw [(u,p)]
    refine ⟨x,localResult x p q f.2,(inner_body_obligations f x _).mpr ⟨p,q,?_,?_,comp_refl _⟩,up⟩
    · exact clamp_satisfies_calls raw [(u,p)] u p List.mem_cons_self
    · exact direct_outward_call_only_needs_raw f.1 raw q [(u,p)] fFits

theorem outer_pair_obligations {s : Nat} (f out : Computation) :
    Typing (scopes := s) [] [.mono f]
      (.pair (.lam (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.var 0))))
        (.app (.var 0) (.lit .unit))) out ↔
    ∃ raw p q t, (∀ ty ∈ CallArrows (outerUses raw q t), Common.Subtype f.1 ty) ∧
      Comp.le Common.model (resultView raw p q t f.2) out := by
  rw [Typing.pair_iff]
  constructor
  · rintro ⟨l,r,a,b,up⟩
    obtain ⟨raw,p,q,leftCall,left⟩ := (local_clamped_arrow_obligations f l).mp a
    obtain ⟨t,rightCall,right⟩ := (exact_call_shape (fun _ => mono_var (v := f) (i := 0) rfl)
      (fun o => Typing.lit_iff _ _ _ o) r).mp b
    refine ⟨raw,p,q,t,?_,le_trans _ _ _ (resPair_mono left right) up⟩
    intro ty yes
    rcases List.mem_cons.mp yes with eq|other
    · exact eq.symm ▸ leftCall
    · exact (List.mem_singleton.mp other).symm ▸ rightCall
  · rintro ⟨raw,p,q,t,needs,up⟩
    refine ⟨localClampedArrow raw p q f.2,evalRows f.2 t,?_,?_,up⟩
    · exact (local_clamped_arrow_obligations f _).mpr ⟨raw,p,q,needs _ List.mem_cons_self,comp_refl _⟩
    · exact (exact_call_shape (fun _ => mono_var (v := f) (i := 0) rfl)
        (fun o => Typing.lit_iff _ _ _ o) _).mpr
        ⟨t,needs _ (List.mem_cons_of_mem _ List.mem_cons_self),comp_refl _⟩

theorem used_and_passed_source_exact (out : Computation) :
    Declarative usedAndPassed out ↔
      ∃ raw p q t r, Comp.le Common.model (entire raw p q t r) out := by
  change Typing [] [] (.lam (.pair (.lam (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.var 0))))
    (.app (.var 0) (.lit .unit)))) out ↔ _
  rw [Typing.lam_iff]
  let calls (w : Computation × Computation × Computation × Computation) :=
    outerUses w.1 w.2.2.1 w.2.2.2
  let result (w : Computation × Computation × Computation × Computation) (r : Common.Row) :=
    resultView w.1 w.2.1 w.2.2.1 w.2.2.2 r
  have saturated := finite_local_call_saturation calls result out
  constructor
  · rintro ⟨f,b,expr,up⟩
    obtain ⟨x,p,q,t,arrows,bound⟩ := (outer_pair_obligations f b).mp expr
    obtain ⟨w,r,found⟩ := saturated.mp ⟨(x,p,q,t),f,arrows,
      le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,bound,Common.rowLe_refl _⟩) up⟩
    exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,r,found⟩
  · rintro ⟨x,p,q,t,r,up⟩
    obtain ⟨w,f,arrows,found⟩ := saturated.mpr ⟨(x,p,q,t),r,up⟩
    exact ⟨f,result w f.2,(outer_pair_obligations f _).mpr
      ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,arrows,comp_refl _⟩,found⟩

end Yulang.I146.C699.Local.Seed.Covariant
