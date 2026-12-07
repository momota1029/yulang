import Yulang.I143UnionPlanResume689

/-! Lower joins and captured representatives form a pointwise least
*witness* of the family constraints. External upper bounds can be
checked exactly against that witness. This is not permission to fix
an unresolved invariant family to the witness for all later uses. -/
namespace Yulang.I143.C689.AnchoredInterval
open Common (Ty Subtype Equivalent)
open FamilyObligations (Plan obligations)
open FamilyFrame (Frame Extends)
open FamilyNormal (bound edges)
open FamilyComponents (labels)
open AnchoredFamily (witness fill anchor Compatible keeps_captures satisfies)

def Feasible (p : Plan n) (captured : Frame n) (ambient v : Fin n → Ty) : Prop :=
  Extends captured ambient v ∧ obligations v p

theorem witness_below_every_model (p : Plan n) (captured : Frame n) (ambient v : Fin n → Ty)
    (fits : Feasible p captured ambient v) (i : Fin n) :
    Subtype (witness p captured ambient i) (v i) := by
  have models := (FamilyNormal.models p v).mp fits.2
  by_cases mem : i ∈ captured
  · rw [witness,ite_eq_left mem,fits.1 i mem]
    exact Common.subtype_refl _
  · simp only [witness,ite_eq_right mem,fill]
    cases found : anchor p captured i with
    | none => exact models.2.2 i
    | some a =>
      obtain ⟨cap,eq⟩ := AnchoredFamily.anchor_given p captured i a found
      change Subtype (ambient a) (v i)
      rw [← fits.1 a cap]
      exact (models.2.1 a i eq).1

def UpperBound (n : Nat) := Fin n × Ty

def FitsUpper (upper : List (UpperBound n)) (v : Fin n → Ty) : Prop :=
  ∀ b ∈ upper, Subtype (v b.1) b.2

theorem exact_interval (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty)
    (upper : List (UpperBound n)) :
    (∃ v, Feasible p captured ambient v ∧ FitsUpper upper v) ↔
      Compatible p captured ambient ∧ FitsUpper upper (witness p captured ambient) := by
  constructor
  · rintro ⟨v,base,upper⟩
    exact ⟨(AnchoredFamily.feasibility p captured ambient).mp ⟨v,base⟩,
      fun i h => Common.subtype_trans (witness_below_every_model p captured ambient v base i.1) (upper i h)⟩
  · rintro ⟨compatible,above⟩
    exact ⟨witness p captured ambient,⟨keeps_captures _ _ _,satisfies _ _ _ compatible⟩,above⟩

theorem local_witness_choice_is_semantic (p : Plan n) (c d : Frame n) (ambient : Fin n → Ty)
    (same : ∀ i, i ∈ c ↔ i ∈ d) (model : Compatible p c ambient) (i : Fin n) :
    Equivalent (witness p c ambient i) (witness p d ambient i) := by
  have cInD : Feasible p d ambient (witness p c ambient) :=
    ⟨fun j h => keeps_captures p c ambient j ((same j).mpr h),satisfies p c ambient model⟩
  have cmodel := (AnchoredFamily.feasibility p d ambient).mp ⟨_,cInD⟩
  have dInC : Feasible p c ambient (witness p d ambient) :=
    ⟨fun j h => keeps_captures p d ambient j ((same j).mp h),satisfies p d ambient cmodel⟩
  exact ⟨witness_below_every_model p c ambient _ dInC i,witness_below_every_model p d ambient _ cInD i⟩

end Yulang.I143.C689.AnchoredInterval
