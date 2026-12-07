import Yulang.I143PipelineImage687

/-! Checked completeness and single-scheme subsumption are distinct.
The witness quantifier is outside the declarative-result quantifier.
A finite solver list can cover a judgement without any one element
covering the other elements. No merge/selection policy is imposed. -/
namespace Yulang.I143.C687.ScopedPrincipality
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open PipelineImage (Image run covered)

def Up (a : Yulang.I141.C675.Alternative s) (out : Computation) : Prop :=
  ∃ (rr : a.RParameters) (vv : a.VParameters), Comp.le Common.model (a.instantiate rr vv) out

def Covers (a other : Yulang.I141.C675.Alternative s) : Prop :=
  ∀ (rr : other.RParameters) (vv : other.VParameters), Up a (other.instantiate rr vv)

def Principal (i : Input s) (o : Outcome s) : Prop :=
  ∃ a ∈ o.alternatives, ∀ out, Declarative i out ↔ Up a out

theorem up_mono {a : Yulang.I141.C675.Alternative s} {x y : Computation}
    (hx : Up a x) (le : Comp.le Common.model x y) : Up a y := by
  obtain ⟨rr,vv,p⟩ := hx
  exact ⟨rr,vv,Subsumption.comp_trans p le⟩

theorem criterion (i : Input s) (ad : i.Admissible) (cert : covered i = true) :
    Principal i (run i) ↔ ∃ a ∈ (run i).alternatives,
      ∀ b ∈ (run i).alternatives, Covers a b := by
  constructor
  · rintro ⟨a,ma,p⟩
    refine ⟨a,ma,fun b mb rr vv => (p _).mp ?_⟩
    exact PipelineImage.sound_unchecked i ad _ ⟨b,mb,rr,vv,
      ⟨⟨Common.subtype_refl _,Common.subtype_refl _⟩,⟨Common.rowLe_refl _,Common.rowLe_refl _⟩⟩⟩
  · rintro ⟨a,ma,sc⟩
    refine ⟨a,ma,fun out => ⟨?_,?_⟩⟩
    · intro h
      obtain ⟨b,mb,rr,vv,eq⟩ := (PipelineImage.complete_checked i ad cert out).mp h
      exact up_mono (sc b mb rr vv) ⟨eq.1.1,eq.2.1⟩
    · rintro ⟨rr,vv,p⟩
      have typed := PipelineImage.sound_unchecked i ad _
        ⟨a,ma,rr,vv,⟨⟨Common.subtype_refl _,Common.subtype_refl _⟩,⟨Common.rowLe_refl _,Common.rowLe_refl _⟩⟩⟩
      exact Subsumption.declarative i _ _ typed p

theorem singleton (i : Input s) (ad : i.Admissible) (cert : covered i = true)
    (a : Yulang.I141.C675.Alternative s) (only : (run i).alternatives = [a]) :
    ∀ out, Declarative i out ↔ Up a out := by
  have p := (criterion i ad cert).mpr ⟨a,by simp [only],?_⟩
  · obtain ⟨b,mb,h⟩ := p
    have e : b = a := by simpa [only] using mb
    subst b
    exact h
  · intro b mb
    have e : b = a := by simpa [only] using mb
    subst b
    exact fun rr vv => ⟨rr,vv,⟨Common.subtype_refl _,Common.rowLe_refl _⟩⟩

theorem least_extracted (i : Input s) (ad : i.Admissible) (cert : covered i = true)
    (minimum : Computation) (lower : ∀ out, Declarative i out ↔ Comp.le Common.model minimum out) :
    ∃ a ∈ (run i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      (∀ out, Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out) ∧
      (∀ out, Declarative i out ↔ Up a out) := by
  have typed := (lower minimum).mpr ⟨Common.subtype_refl _,Common.rowLe_refl _⟩
  obtain ⟨a,ma,rr,vv,eq⟩ := (PipelineImage.complete_checked i ad cert minimum).mp typed
  have sub (out : Computation) : Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out :=
    (lower out).trans ⟨fun h => Subsumption.comp_trans ⟨eq.1.1,eq.2.1⟩ h,
      fun h => Subsumption.comp_trans ⟨eq.1.2,eq.2.2⟩ h⟩
  refine ⟨a,ma,rr,vv,sub,fun out => ⟨fun h => ⟨rr,vv,(sub out).mp h⟩,?_⟩⟩
  rintro ⟨r,v,p⟩
  exact Subsumption.declarative i _ _ (PipelineImage.sound_unchecked i ad _
    ⟨a,ma,r,v,⟨⟨Common.subtype_refl _,Common.subtype_refl _⟩,⟨Common.rowLe_refl _,Common.rowLe_refl _⟩⟩⟩) p

end Yulang.I143.C687.ScopedPrincipality
