import Yulang.I143FamilyNormal689

/-! Exact feasibility in a fixed surrounding family environment.
An anchored component uses one equivalent ambient anchor; it never
replaces the type of a captured slot. Unanchored components may use
the lower join as a witness, without declaring it the only solution. -/
namespace Yulang.I143.C689.AnchoredFamily
open Common (Ty Equivalent Subtype)
open FamilyObligations (Plan obligations)
open FamilyNormal (IDs edges bound EqualOnGroups)
open FamilyComponents (labels)
open FamilyFrame (Frame Extends)

def anchor (p : Plan n) (captured : Frame n) (i : Fin n) : Option (Fin n) :=
  captured.find? (fun k => decide (labels (edges p) k = labels (edges p) i))

theorem anchor_given (p : Plan n) (captured : Frame n) (i a : Fin n)
    (hit : anchor p captured i = some a) :
    a ∈ captured ∧ labels (edges p) a = labels (edges p) i := by
  have test : (fun k : Fin n => decide (labels (edges p) k = labels (edges p) i)) a = true :=
    List.find?_some (p := fun k : Fin n => decide (labels (edges p) k = labels (edges p) i)) (a := a) (l := captured) hit
  exact ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true test⟩

theorem anchor_exists (p : Plan n) (captured : Frame n) (i : Fin n) (h : i ∈ captured) :
    ∃ k, anchor p captured i = some k := by
  cases hFind : anchor p captured i with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have bad := List.find?_eq_none.mp hFind i h
    exact False.elim (bad (decide_eq_true rfl))

theorem anchor_same_group (p : Plan n) (captured : Frame n) (i j : Fin n)
    (eq : labels (edges p) i = labels (edges p) j) :
    anchor p captured i = anchor p captured j := by simp only [anchor,eq]

def fill (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) (i : Fin n) : Ty :=
  match anchor p captured i with
  | some a => ambient a
  | none => bound p i

def witness (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) (i : Fin n) : Ty :=
  if i ∈ captured then ambient i else fill p captured ambient i

def Compatible (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) : Prop :=
  IDs p ∧
    (∀ i ∈ captured, Subtype (bound p i) (ambient i)) ∧
    (∀ i ∈ captured, ∀ j ∈ captured, labels (edges p) i = labels (edges p) j →
      Equivalent (ambient i) (ambient j))

theorem keeps_captures (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) :
    Extends captured ambient (witness p captured ambient) :=
  fun _ h => ite_eq_left h

theorem fill_constant (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) (i j : Fin n)
    (eq : labels (edges p) i = labels (edges p) j) :
      fill p captured ambient i = fill p captured ambient j := by
  rw [fill,fill,anchor_same_group p captured i j eq,FamilyNormal.bound_same_group p eq]

theorem witness_equiv_fill (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty)
    (good : Compatible p captured ambient) (i : Fin n) :
    Equivalent (witness p captured ambient i) (fill p captured ambient i) := by
  by_cases cap : i ∈ captured
  · obtain ⟨a,found⟩ := anchor_exists p captured i cap
    obtain ⟨mem,eq⟩ := anchor_given p captured i a found
    simpa only [witness,ite_eq_left cap,fill,found] using good.2.2 i cap a mem eq.symm
  · simp only [witness,ite_eq_right cap]
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

theorem satisfies (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty)
    (good : Compatible p captured ambient) : obligations (witness p captured ambient) p := by
  refine (FamilyNormal.models p _).mpr ⟨good.1,?_,?_⟩
  · intro i j eq
    have a := witness_equiv_fill p captured ambient good i
    have b := witness_equiv_fill p captured ambient good j
    rw [fill_constant p captured ambient i j eq] at a
    exact Common.equivalent_trans a ⟨b.2,b.1⟩
  · intro i
    by_cases cap : i ∈ captured
    · simpa only [witness,ite_eq_left cap] using good.2.1 i cap
    · simp only [witness,ite_eq_right cap,fill]
      cases found : anchor p captured i with
      | none => exact Common.subtype_refl _
      | some a =>
        obtain ⟨mem,eq⟩ := anchor_given p captured i a found
        rw [← FamilyNormal.bound_same_group p eq]
        exact good.2.1 a mem

theorem feasibility (p : Plan n) (captured : Frame n) (ambient : Fin n → Ty) :
    (∃ v, Extends captured ambient v ∧ obligations v p) ↔ Compatible p captured ambient := by
  constructor
  · rintro ⟨v,ext,ob⟩
    obtain ⟨ids,groups,lower⟩ := (FamilyNormal.models p v).mp ob
    exact ⟨ids,fun i h => ext i h ▸ lower i,
      fun i a j b eq => ext i a ▸ ext j b ▸ groups i j eq⟩
  · intro h
    exact ⟨witness p captured ambient,keeps_captures _ _ _,satisfies _ _ _ h⟩

end Yulang.I143.C689.AnchoredFamily
