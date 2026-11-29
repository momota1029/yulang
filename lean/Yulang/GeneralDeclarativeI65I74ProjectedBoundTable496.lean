import Yulang.GeneralDeclarativeI65I74ProjectedLowerCut496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias Knows constructorTag alias_refl alias_symm)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)

abbrev BoundPairs496 := List (Nat × Nat)

def ordinaryPair496 : PresenceNormalForm.Atom Nat → Option (Nat × Nat)
  | .tyLe (.var a) (.var b) => some (a,b)
  | _ => none

def boundGenerators496 (s : State) : BoundPairs496 :=
  s.normal.intervals ++ s.normal.ordinary.filterMap ordinaryPair496

def checkBoundClosure496 (s : State) (p : BoundPairs496) : Bool :=
  (boundGenerators496 s).all (fun edge => p.contains edge) &&
  p.all (fun e => p.all (fun f => if e.2 = f.1 then p.contains (e.1,f.2) else true))

structure BoundClosure496 (s : State) (p : BoundPairs496) : Prop where
  contains : ∀ e ∈ boundGenerators496 s, e ∈ p
  trans : ∀ a b c, (a,b) ∈ p → (b,c) ∈ p → (a,c) ∈ p

theorem check_bound_closure_exact496 (s : State) (p : BoundPairs496) :
    checkBoundClosure496 s p = true ↔ BoundClosure496 s p := by
  simp only [checkBoundClosure496,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨gen,h⟩
    refine ⟨gen,?_⟩
    intro a b c x y
    simpa using h (a,b) x (b,c) y
  · intro h
    refine ⟨h.contains,?_⟩
    rintro ⟨a,b⟩ x ⟨d,c⟩ y
    by_cases matchPoint : b = d
    · subst d
      simpa using h.trans a b c x y
    · simp [matchPoint]

theorem every_bound_is_reflexive_or_in_the_table496 {s : State} {p : BoundPairs496}
    (closed : BoundClosure496 s p) {a b} (bnd : Bound s.normal a b) :
    a = b ∨ (a,b) ∈ p := by
  induction bnd with
  | refl => exact .inl rfl
  | interval seen => exact .inr (closed.contains _ (List.mem_append_left _ seen))
  | constraint seen =>
    exact .inr (closed.contains _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_,seen,rfl⟩)))
  | trans _ _ ihFirst ihLast =>
    rcases ihFirst with rfl|first
    · exact ihLast
    rcases ihLast with eq|last
    · exact .inr (eq ▸ first)
    · exact .inr (closed.trans _ _ _ first last)

def boundNames496 (s : State) : List Nat :=
  (boundGenerators496 s).flatMap fun e => [e.1,e.2]

def boundPairPool496 (s : State) : BoundPairs496 :=
  (boundNames496 s).flatMap fun a => (boundNames496 s).map fun b => (a,b)

theorem bound_pair_pool_exact496 (s : State) (a b : Nat) :
    (a,b) ∈ boundPairPool496 s ↔ a ∈ boundNames496 s ∧ b ∈ boundNames496 s := by
  simp only [boundPairPool496,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨a,h,b,k,rfl,rfl⟩

theorem generator_has_bound_and_endpoints496 {s : State} {a b : Nat}
    (g : (a,b) ∈ boundGenerators496 s) :
    Bound s.normal a b ∧ a ∈ boundNames496 s ∧ b ∈ boundNames496 s := by
  have names : a ∈ boundNames496 s ∧ b ∈ boundNames496 s :=
    ⟨List.mem_flatMap.mpr ⟨(a,b),g,by simp⟩,List.mem_flatMap.mpr ⟨(a,b),g,by simp⟩⟩
  refine ⟨?_,names⟩
  rcases List.mem_append.mp g with interval|atomHit
  · exact .interval interval
  · obtain ⟨atom,there,eq⟩ := List.mem_filterMap.mp atomHit
    unfold ordinaryPair496 at eq
    split at eq <;> try contradiction
    cases eq
    exact .constraint there

/-- The executable checker need not compute this table. This existence
result proves finite representability using the independent bound logic. -/
theorem exact_finite_normal_bound_table_exists496 (s : State) :
    ∃ p : BoundPairs496, BoundClosure496 s p ∧
      ∀ a b, (a,b) ∈ p ↔ a ∈ boundNames496 s ∧ b ∈ boundNames496 s ∧ Bound s.normal a b := by
  classical
  let p := (boundPairPool496 s).filter (fun e => decide (Bound s.normal e.1 e.2))
  have exactP (a b : Nat) : (a,b) ∈ p ↔
      a ∈ boundNames496 s ∧ b ∈ boundNames496 s ∧ Bound s.normal a b := by
    simp only [p,List.mem_filter,bound_pair_pool_exact496,decide_eq_true_eq]
    exact and_assoc
  refine ⟨p,⟨?_,?_⟩,exactP⟩
  · rintro ⟨a,b⟩ g
    obtain ⟨edge,x,y⟩ := generator_has_bound_and_endpoints496 g
    exact (exactP a b).mpr ⟨x,y,edge⟩
  · intro a b c first last
    obtain ⟨aIn,_,lo⟩ := (exactP _ _).mp first
    obtain ⟨_,cIn,hi⟩ := (exactP _ _).mp last
    exact (exactP a c).mpr ⟨aIn,cIn,.trans lo hi⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
