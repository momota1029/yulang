import Yulang.GeneralDeclarativeI65I74GeneratedMixedRoster506
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWitnessBound349 (Path replay check)
open OpenTail414 (initialBounds496 boundGenerators496 ordinaryPair496)
open OpenTail414.FiniteClosure496 (Graph via)

def originalBoundSeedPath506 (s : GeneralDeclarativeHead320.State) (a b : Nat) : Option Path :=
  (((List.range s.normal.intervals.length).map Path.interval) ++
    ((List.range s.normal.ordinary.length).map Path.constraint)).find? (check s a b)

theorem original_path_seed_replays_at_its_two_requested_names506
    (s : GeneralDeclarativeHead320.State) (a b : Nat) {path : Path}
    (read : originalBoundSeedPath506 s a b = some path) :
    check s a b path = true := List.find?_some read

private theorem interval_seed_path_at_exact_original_index506
    (s : GeneralDeclarativeHead320.State) (i a b : Nat) :
    check s a b (.interval i) = true ↔ s.normal.intervals[i]? = some (a,b) := by
  simp only [check,replay]
  split <;> simp_all

private theorem constraint_seed_path_at_exact_original_index506
    (s : GeneralDeclarativeHead320.State) (i a b : Nat) :
    check s a b (.constraint i) = true ↔
      s.normal.ordinary[i]? = some (.tyLe (.var a) (.var b)) := by
  simp only [check,replay]
  split
  · simp_all
  · constructor
    · intro h; cases h
    · intro h
      rename_i no
      exact False.elim (no a b h)

theorem original_seed_path_exists_exactly_for_the_old_generator506
    (s : GeneralDeclarativeHead320.State) (a b : Nat) :
    (originalBoundSeedPath506 s a b).isSome = initialBounds496 s a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [originalBoundSeedPath506,List.isSome_find?,List.any_eq_true,
    initialBounds496,OpenTail414.FiniteClosure496.lookup,List.contains_iff_mem]
  constructor
  · rintro ⟨path,seen,valid⟩
    rcases List.mem_append.mp seen with int|atom
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp int
      exact List.mem_append_left _
        (List.mem_of_getElem? ((interval_seed_path_at_exact_original_index506 ..).mp valid))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp atom
      have row := (constraint_seed_path_at_exact_original_index506 ..).mp valid
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? row,rfl⟩)
  · intro seen
    rcases List.mem_append.mp seen with int|atoms
    · obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp int
      have inBounds := (List.getElem?_eq_some_iff.mp row).1
      exact ⟨.interval i,List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr inBounds,rfl⟩),
        (interval_seed_path_at_exact_original_index506 ..).mpr row⟩
    · obtain ⟨atom,used,pair⟩ := List.mem_filterMap.mp atoms
      have eq : atom = .tyLe (.var a) (.var b) := by
        unfold ordinaryPair496 at pair
        split at pair <;> try contradiction
        cases pair
        rfl
      subst atom
      obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp used
      have inBounds := (List.getElem?_eq_some_iff.mp row).1
      exact ⟨.constraint i,List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr inBounds,rfl⟩),
        (constraint_seed_path_at_exact_original_index506 ..).mpr row⟩

theorem indexed_old_paths_compose_without_changing_their_endpoints506
    (s : GeneralDeclarativeHead320.State) (a k b : Nat) (first last : Path)
    (left : check s a k first = true) (right : check s k b last = true) :
    check s a b (.compose first last) = true := by
  cases l : replay s first with
  | none => simp [check,l] at left
  | some lower =>
    cases r : replay s last with
    | none => simp [check,r] at right
    | some upper =>
      have h₁ : lower.lower = a ∧ lower.upper = k := by simpa [check,l] using left
      have h₂ : upper.lower = k ∧ upper.upper = b := by simpa [check,r] using right
      have joins : lower.upper = upper.lower := h₁.2.trans h₂.1.symm
      simp [check,replay,l,r,Bind.bind,Option.bind,joins,h₁.1,h₂.2]

abbrev IndexedPathGraph506 := Nat → Nat → Option Path

def pathGraphBool506 (g : IndexedPathGraph506) : Graph :=
  fun a b => (g a b).isSome

def routeViaPivot506 (g : IndexedPathGraph506) (k a b : Nat) : Option Path :=
  match g a b with
  | some path => some path
  | none => do
    let left ← g a k
    let right ← g k b
    pure (.compose left right)

theorem labelled_pivot_projects_to_the_existing_boolean_pivot506
    (g : IndexedPathGraph506) (k : Nat) :
    pathGraphBool506 (routeViaPivot506 g k) = via (pathGraphBool506 g) k := by
  funext a b
  cases existing : g a b with
  | some path => simp [pathGraphBool506,via,routeViaPivot506,existing]
  | none =>
    cases l : g a k <;> cases r : g k b <;>
      simp [pathGraphBool506,via,routeViaPivot506,existing,l,r,Bind.bind,Option.bind]

def IndexedPathsReplay506 (s : GeneralDeclarativeHead320.State) (g : IndexedPathGraph506) : Prop :=
  ∀ a b path, g a b = some path → check s a b path = true

theorem labelled_pivot_retains_real_checkable_old_paths506
    (s : GeneralDeclarativeHead320.State) (g : IndexedPathGraph506)
    (valid : IndexedPathsReplay506 s g) (k : Nat) :
    IndexedPathsReplay506 s (routeViaPivot506 g k) := by
  intro a b path h
  unfold routeViaPivot506 at h
  cases previous : g a b with
  | some old =>
    have eq : old = path := Option.some.inj (by simpa [previous] using h)
    subst path
    exact valid a b old previous
  | none =>
    simp only [previous,Bind.bind] at h
    obtain ⟨l,first,remaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,last,eq⟩ := Option.bind_eq_some_iff.mp remaining
    have same : .compose l r = path := Option.some.inj eq
    subst path
    exact indexed_old_paths_compose_without_changing_their_endpoints506 s a k b l r
      (valid a k l first) (valid k b r last)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
