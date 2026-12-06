import FiberCheck668

namespace Dots.I134.C668
open Yulang.Effects Dots.I134.C667

def BoundedRows (palette : List A) (row : I → List A) : Prop :=
  ∀ i, Incl (row i) palette

/-- Keep every exact member permitted by the visible row and by all fixed
upper rows. The finite palette is external available evidence, not a
source-level completion or a choice of language defaults. -/
def ceilingRow {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (display : I → List B) (i : I) : List A :=
  palette.filter fun a =>
    decide (f a ∈ display i) &&
      (fixedSuccessors vertices reach fixed i).all (fun row => decide (a ∈ row))

theorem ceiling_member {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (display : I → List B) (i : I) (a : A) :
    a ∈ ceilingRow palette f vertices reach fixed display i ↔
    a ∈ palette ∧ f a ∈ display i ∧ ∀ j row, reach i j → fixed j = some row → a ∈ row := by
  simp only [ceilingRow,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨p,d,ok⟩
    exact ⟨p,d,fun j row ij hr => ok row ((fixed_targets_exact _ _ _ _ _).mpr ⟨j,all j,ij,hr⟩)⟩
  · rintro ⟨p,d,ok⟩
    refine ⟨p,d,?_⟩
    intro row hr
    obtain ⟨j,_,ij,eq⟩ := (fixed_targets_exact _ _ _ _ _).mp hr
    exact ok j row ij eq

theorem ceiling_flows {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach]
    (trans : ∀ i j k, reach i j → reach j k → reach i k) (fixed : I → Option (List A))
    (display : I → List B) (visible : Flow reach display) :
    Flow reach (ceilingRow palette f vertices reach fixed display) := by
  intro i j ij a ha
  obtain ⟨p,d,ok⟩ := (ceiling_member palette f vertices all reach fixed display i a).mp ha
  exact (ceiling_member palette f vertices all reach fixed display j a).mpr
    ⟨p,visible i j ij _ d,fun k row jk eq => ok k row (trans _ _ _ ij jk) eq⟩

theorem lift_below_ceiling {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (display : I → List B) (v : I → List A)
    (within : BoundedRows palette v) (flow : Flow reach v)
    (anchor : Extends fixed v) (projection : Projects f display v) :
    ∀ i, Incl (v i) (ceilingRow palette f vertices reach fixed display i) := by
  intro i a ha
  apply (ceiling_member palette f vertices all reach fixed display i a).mpr
  exact ⟨within i a ha,(projection i).1 _ (List.mem_map.mpr ⟨a,ha,rfl⟩),
    fun j row ij eq => (anchor j row eq).1 _ (flow i j ij _ ha)⟩

/-- If a finite-palette completion exists, its pointwise greatest exact
row assignment is itself a valid completion. This avoids choosing one
representative and preserves fixed rows extensionally. It does not give
a least completion. -/
theorem ceiling_is_greatest_solution {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (refl : ∀ i, reach i i)
    (trans : ∀ i j k, reach i j → reach j k → reach i k) (fixed : I → Option (List A))
    (display : I → List B)
    (existsModel : ∃ v, BoundedRows palette v ∧ Flow reach v ∧
      Extends fixed v ∧ Projects f display v) :
    let greatest := ceilingRow palette f vertices reach fixed display
    BoundedRows palette greatest ∧ Flow reach greatest ∧
    Extends fixed greatest ∧ Projects f display greatest ∧
    ∀ v, BoundedRows palette v → Flow reach v → Extends fixed v → Projects f display v →
      ∀ i, Incl (v i) (greatest i) := by
  obtain ⟨v,within,flow,anchor,projection⟩ := existsModel
  have visible := (lift_necessities _ _ _ _ _ flow anchor projection).1
  have upper := lift_below_ceiling palette f vertices all reach fixed display v
    within flow anchor projection
  let test := ceiling_member palette f vertices all reach fixed display
  refine ⟨?_,ceiling_flows palette f vertices all reach trans fixed display visible,?_,?_,?_⟩
  · intro i a h
    exact ((test i a).mp h).1
  · intro i row eq
    refine ⟨?_,?_⟩
    · intro a h
      exact ((test i a).mp h).2.2 i row (refl i) eq
    · intro a h
      exact upper i a ((anchor i row eq).2 a h)
  · intro i
    constructor
    · intro b h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact ((test i a).mp ha).2.1
    · intro b h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((projection i).2 b h)
      exact List.mem_map.mpr ⟨a,upper i a ha,rfl⟩
  · intro w a b c d
    exact lift_below_ceiling palette f vertices all reach fixed display w a b c d

theorem ceiling_check_complete {I A B : Type} [DecidableEq A] [DecidableEq B]
    (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (refl : ∀ i, reach i i)
    (trans : ∀ i j k, reach i j → reach j k → reach i k) (fixed : I → Option (List A))
    (display : I → List B) :
    (∃ v, BoundedRows palette v ∧ Flow reach v ∧ Extends fixed v ∧ Projects f display v) ↔
    (Flow reach display ∧
      Extends fixed (ceilingRow palette f vertices reach fixed display) ∧
      Projects f display (ceilingRow palette f vertices reach fixed display)) := by
  constructor
  · intro h
    have q := ceiling_is_greatest_solution palette f vertices all reach refl trans fixed display h
    obtain ⟨w,_,b,c,d⟩ := h
    exact ⟨(lift_necessities _ _ _ _ w b c d).1,q.2.2.1,q.2.2.2.1⟩
  · rintro ⟨visible,anchor,proj⟩
    refine ⟨ceilingRow palette f vertices reach fixed display,?_,
      ceiling_flows palette f vertices all reach trans fixed display visible,anchor,proj⟩
    intro i a ha
    exact ((ceiling_member palette f vertices all reach fixed display i a).mp ha).1

#print axioms ceiling_member
#print axioms ceiling_flows
#print axioms lift_below_ceiling
#print axioms ceiling_is_greatest_solution
#print axioms ceiling_check_complete


def oneVisible (row : List Nat) : Prop := SameRow (row.map (fun _ => false)) [false]

theorem singletons_same_visible (n : Nat) : oneVisible [n] := by
  exact ⟨fun _ a => a,fun _ a => a⟩

/-- A common exact choice is not in general principal at the lower end.
With two operation names in one displayed fiber, the two singleton lifts
represent the same family row without a least member among valid lifts. -/
theorem no_least_two_name_completion :
    ¬ ∃ row, Incl row [0,1] ∧ oneVisible row ∧
      ∀ other, Incl other [0,1] → oneVisible other → Incl row other := by
  rintro ⟨row,bounded,same,least⟩
  obtain ⟨a,ma,_⟩ := List.mem_map.mp (same.2 false (by simp))
  have low := least [0] (by intro x h; simp at h; simp [h]) (singletons_same_visible 0)
  have high := least [1] (by intro x h; simp at h; simp [h]) (singletons_same_visible 1)
  have e := (List.mem_singleton.mp (low a ma)).symm.trans (List.mem_singleton.mp (high a ma))
  contradiction

theorem member_bounded_by_sum (n : Nat) (xs : List Nat) (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp
    · have x := ih m
      simp only [List.sum_cons]
      omega

/-- If infinitely many exact keys inhabit one fiber, a greatest finite row
can fail to exist without a supplied finite palette. This is not a claim
that a concrete Yulang signature always has infinitely many names. -/
theorem no_greatest_unbounded_name_completion :
    ¬ ∃ row, oneVisible row ∧ ∀ other, oneVisible other → Incl other row := by
  rintro ⟨row,_,great⟩
  have h := great [row.sum+1] (singletons_same_visible (row.sum+1)) (row.sum+1) (by simp)
  have bound := member_bounded_by_sum _ _ h
  omega

#print axioms singletons_same_visible
#print axioms no_least_two_name_completion
#print axioms member_bounded_by_sum
#print axioms no_greatest_unbounded_name_completion

end Dots.I134.C668
