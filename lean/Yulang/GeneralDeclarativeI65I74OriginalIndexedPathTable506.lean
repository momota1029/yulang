import Yulang.GeneralDeclarativeI65I74OriginalBoundPathLabels506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWitnessBound349 (Path check)
open OpenTail414 (initialBounds496 boundNames496 bound_graph_is_contained496 directedBoundGraph496
  checkDirectBound496)
open OpenTail414.FiniteClosure496 (Graph Contained close via product mem_product run_eq close_contained)

abbrev IndexedPathTable506 := List ((Nat × Nat) × Path)

def tabulateIndexedPaths506 (names : List Nat) (g : IndexedPathGraph506) : IndexedPathTable506 :=
  (product names).filterMap fun pair => (g pair.1 pair.2).map (pair,·)

def lookupIndexedPath506 (table : IndexedPathTable506) : IndexedPathGraph506 :=
  fun a b => (table.find? (fun e => decide (e.1 = (a,b)))).map Prod.snd

private theorem indexed_table_lookup_is_exact_for_presence_of_a_label506
    (table : IndexedPathTable506) (a b : Nat) :
    (lookupIndexedPath506 table a b).isSome = true ↔ ∃ path, ((a,b),path) ∈ table := by
  simp only [lookupIndexedPath506,Option.isSome_map,List.isSome_find?,List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨x,y⟩,tag⟩,seen,key⟩
    cases key
    exact ⟨tag,seen⟩
  · rintro ⟨tag,seen⟩
    exact ⟨((a,b),tag),seen,rfl⟩

private theorem indexed_tabulation_members_are_actual_graph_labels506
    (names : List Nat) (g : IndexedPathGraph506) (a b : Nat) (path : Path) :
    ((a,b),path) ∈ tabulateIndexedPaths506 names g ↔
      a ∈ names ∧ b ∈ names ∧ g a b = some path := by
  simp only [tabulateIndexedPaths506,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y⟩,atPair,present⟩
    cases h : g x y with
    | none => simp [h] at present
    | some label =>
      have eq := Option.some.inj (by simpa only [h,Option.map_some] using present)
      cases eq
      have ht := (mem_product names a b).mp atPair
      exact ⟨ht.1,ht.2,h⟩
  · rintro ⟨al,bl,h⟩
    exact ⟨(a,b),(mem_product names a b).mpr ⟨al,bl⟩,by simp [h]⟩

theorem labelled_tabulation_preserves_the_bool_on_a_supported_graph506
    (names : List Nat) (g : IndexedPathGraph506) (support : Contained (pathGraphBool506 g) names) :
    pathGraphBool506 (lookupIndexedPath506 (tabulateIndexedPaths506 names g)) = pathGraphBool506 g := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  change (lookupIndexedPath506 (tabulateIndexedPaths506 names g) a b).isSome = true ↔
    (g a b).isSome = true
  rw [indexed_table_lookup_is_exact_for_presence_of_a_label506]
  constructor
  · rintro ⟨tag,found⟩
    have eq := (indexed_tabulation_members_are_actual_graph_labels506 names g a b tag).mp found
    simp [eq.2.2]
  · intro existsLabel
    have namesUsed := support a b existsLabel
    cases label : g a b with
    | none => simp [label] at existsLabel
    | some path =>
      exact ⟨path,(indexed_tabulation_members_are_actual_graph_labels506 names g a b path).mpr
        ⟨namesUsed.1,namesUsed.2,label⟩⟩

theorem labelled_tabulation_does_not_invent_an_old_path506
    (s : GeneralDeclarativeHead320.State) (names : List Nat) (g : IndexedPathGraph506)
    (valid : IndexedPathsReplay506 s g) :
    IndexedPathsReplay506 s (lookupIndexedPath506 (tabulateIndexedPaths506 names g)) := by
  intro a b path output
  let pred : ((Nat × Nat) × Path) → Bool := fun e => decide (e.1 = (a,b))
  let data := tabulateIndexedPaths506 names g
  cases read : data.find? pred with
  | none =>
    change ((data.find? pred).map Prod.snd) = some path at output
    simp [read] at output
  | some entry =>
    change ((data.find? pred).map Prod.snd) = some path at output
    have out : entry.2 = path := by simpa [read] using output
    have hit : pred entry = true := List.find?_some read
    have key : entry.1 = (a,b) := of_decide_eq_true hit
    have present : entry ∈ data := List.mem_of_find?_eq_some read
    have fixed : ((a,b),path) ∈ data := by
      rcases entry with ⟨⟨x,y⟩,lab⟩
      cases key
      cases out
      exact present
    exact valid a b path ((indexed_tabulation_members_are_actual_graph_labels506 names g a b path).mp fixed).2.2

def closeIndexedPathTable506 (names : List Nat) : List Nat → IndexedPathTable506 → IndexedPathTable506
  | [],table => table
  | k::ks,table =>
    let prev := closeIndexedPathTable506 names ks table
    tabulateIndexedPaths506 names (routeViaPivot506 (lookupIndexedPath506 prev) k)

theorem labelled_table_closure_has_exactly_the_old_boolean_projection506
    (names pivots : List Nat) (table : IndexedPathTable506)
    (support : Contained (pathGraphBool506 (lookupIndexedPath506 table)) names) :
    pathGraphBool506 (lookupIndexedPath506 (closeIndexedPathTable506 names pivots table)) =
      close pivots (pathGraphBool506 (lookupIndexedPath506 table)) := by
  induction pivots with
  | nil => rfl
  | cons k ks ih =>
    let past := lookupIndexedPath506 (closeIndexedPathTable506 names ks table)
    have hp : Contained (pathGraphBool506 (routeViaPivot506 past k)) names := by
      rw [labelled_pivot_projects_to_the_existing_boolean_pivot506,show pathGraphBool506 past = _ from ih]
      exact close_contained support (k::ks)
    rw [closeIndexedPathTable506,labelled_tabulation_preserves_the_bool_on_a_supported_graph506 _ _ hp,
      labelled_pivot_projects_to_the_existing_boolean_pivot506,ih]
    rfl

theorem labelled_table_closure_keeps_each_physical_path_replayable506
    (s : GeneralDeclarativeHead320.State) (names pivots : List Nat) (table : IndexedPathTable506)
    (valid : IndexedPathsReplay506 s (lookupIndexedPath506 table)) :
    IndexedPathsReplay506 s (lookupIndexedPath506 (closeIndexedPathTable506 names pivots table)) := by
  induction pivots with
  | nil => exact valid
  | cons k ks ih =>
    exact labelled_tabulation_does_not_invent_an_old_path506 s names _
      (labelled_pivot_retains_real_checkable_old_paths506 s _ ih k)

def originalIndexedBoundTable506 (s : GeneralDeclarativeHead320.State) : IndexedPathTable506 :=
  let names := (boundNames496 s).eraseDups
  closeIndexedPathTable506 names names (tabulateIndexedPaths506 names (originalBoundSeedPath506 s))

theorem original_labelled_bound_table_represents_the_retained_graph506
    (s : GeneralDeclarativeHead320.State) :
    pathGraphBool506 (lookupIndexedPath506 (originalIndexedBoundTable506 s)) = directedBoundGraph496 s := by
  let unique := (boundNames496 s).eraseDups
  have seed : pathGraphBool506 (originalBoundSeedPath506 s) = initialBounds496 s := by
    funext a b
    exact original_seed_path_exists_exactly_for_the_old_generator506 s a b
  have supported : Contained (initialBounds496 s) unique := by
    intro a b edge
    have h := bound_graph_is_contained496 s a b edge
    exact ⟨List.mem_eraseDups.mpr h.1,List.mem_eraseDups.mpr h.2⟩
  have tab := labelled_tabulation_preserves_the_bool_on_a_supported_graph506 unique
    (originalBoundSeedPath506 s) (seed ▸ supported)
  have support : Contained (pathGraphBool506 (lookupIndexedPath506
      (tabulateIndexedPaths506 unique (originalBoundSeedPath506 s)))) unique := by
    rw [tab,seed]
    exact supported
  unfold originalIndexedBoundTable506
  rw [labelled_table_closure_has_exactly_the_old_boolean_projection506 _ _ _ support,tab,seed]
  change close unique (initialBounds496 s) = _
  rw [directedBoundGraph496,run_eq (bound_graph_is_contained496 s)]
  funext a b
  exact Bool.eq_iff_iff.mpr
    ((OpenTail414.FiniteClosure496.close_exact supported a b).trans
      (OpenTail414.FiniteClosure496.close_exact (bound_graph_is_contained496 s) a b).symm)

def readOriginalIndexedBoundPath506 (s : GeneralDeclarativeHead320.State) (a b : Nat) : Option Path :=
  if a=b then some (.refl a) else lookupIndexedPath506 (originalIndexedBoundTable506 s) a b

theorem read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506
    (s : GeneralDeclarativeHead320.State) (a b : Nat) :
    (readOriginalIndexedBoundPath506 s a b).isSome = checkDirectBound496 s a b := by
  by_cases equal : a=b
  · simp [readOriginalIndexedBoundPath506,checkDirectBound496,equal]
  · have h := congrFun (congrFun (original_labelled_bound_table_represents_the_retained_graph506 s) a) b
    simpa [readOriginalIndexedBoundPath506,checkDirectBound496,pathGraphBool506,equal] using h

theorem returned_original_indexed_bound_is_an_actual_old_wire_path506
    (s : GeneralDeclarativeHead320.State) (a b : Nat) {path : Path}
    (found : readOriginalIndexedBoundPath506 s a b = some path) :
    check s a b path = true := by
  by_cases equal : a=b
  · have eq : .refl a = path := Option.some.inj (by simpa [readOriginalIndexedBoundPath506,equal] using found)
    subst b
    subst path
    simp [check,GeneralDeclarativeWitnessBound349.replay]
  · have lookup : lookupIndexedPath506 (originalIndexedBoundTable506 s) a b = some path := by
      simpa [readOriginalIndexedBoundPath506,equal] using found
    exact labelled_table_closure_keeps_each_physical_path_replayable506 s _ _ _
      (labelled_tabulation_does_not_invent_an_old_path506 s _ _
        (fun x y _ => original_path_seed_replays_at_its_two_requested_names506 s x y)) a b path lookup

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
