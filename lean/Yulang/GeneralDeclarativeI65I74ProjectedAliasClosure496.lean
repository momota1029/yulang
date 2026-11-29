import Yulang.GeneralDeclarativeI65I74ProjectedTabulatedClosure496
import Yulang.GeneralDeclarativeI65I74FiniteProjectedUnknown496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias Knows constructorTag alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)
open FiniteClosure496 (Graph Walk Contained)

def initialBounds496 (s : State) : Graph := FiniteClosure496.lookup (boundGenerators496 s)

theorem bound_graph_is_contained496 (s : State) : Contained (initialBounds496 s) (boundNames496 s) := by
  intro a b used
  exact (generator_has_bound_and_endpoints496 (List.contains_iff_mem.mp used)).2

def directedBoundGraph496 (s : State) : Graph :=
  FiniteClosure496.run (boundNames496 s) (initialBounds496 s)

theorem check_directed_bound_exact496 (s : State) (a b : Nat) :
    (a = b ∨ directedBoundGraph496 s a b = true) ↔ Bound s.normal a b := by
  constructor
  · rintro (rfl|edge)
    · exact .refl _
    have walked := (FiniteClosure496.run_exact (bound_graph_is_contained496 s) a b).mp edge
    clear edge
    induction walked with
    | step yes => exact (generator_has_bound_and_endpoints496 (List.contains_iff_mem.mp yes)).1
    | along _ _ first last => exact .trans first last
  · intro bnd
    suffices legit : a = b ∨ Walk (initialBounds496 s) a b by
      exact legit.elim Or.inl (fun w => Or.inr ((FiniteClosure496.run_exact (bound_graph_is_contained496 s) a b).mpr w))
    induction bnd with
    | refl => exact .inl rfl
    | interval seen => exact .inr (.step (List.contains_iff_mem.mpr (List.mem_append_left _ seen)))
    | constraint seen => exact .inr (.step (List.contains_iff_mem.mpr
         (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,seen,rfl⟩))))
    | trans _ _ first last =>
      rcases first with rfl|firstPath
      · exact last
      rcases last with rfl|lastPath
      · exact .inr firstPath
      · exact .inr (.along firstPath lastPath)

def variablePair496 (row : Equation) : Option (Nat × Nat) :=
  match row.right with
  | .variable n => some (row.left,n)
  | _ => none

def visibleVariablePairs496 (t : Table) : BoundPairs496 :=
  (visible t).filterMap variablePair496

theorem variable_pair_exact496 (t : Table) (a b : Nat) :
    (a,b) ∈ visibleVariablePairs496 t ↔ (⟨a,.variable b⟩ : Equation) ∈ visible t := by
  rw [visibleVariablePairs496,List.mem_filterMap]
  constructor
  · rintro ⟨⟨left,expr⟩,hit,written⟩
    cases expr with
    | «variable» n =>
      have : left = a ∧ n = b := by simpa [variablePair496] using written
      obtain ⟨rfl,rfl⟩ := this
      exact hit
    | primitive | nominal | record | variant | join => simp [variablePair496] at written
  · intro hit
    exact ⟨⟨a,.variable b⟩,hit,rfl⟩

def aliasNames496 (s : State) (t : Table) : List Nat :=
  boundNames496 s ++ (visibleVariablePairs496 t).flatMap fun e => [e.1,e.2]

def initialProjectedAliases496 (s : State) (t : Table) : Graph :=
  let directed := directedBoundGraph496 s
  let vars := visibleVariablePairs496 t
  fun a b => (directed a b && directed b a) || (vars.contains (a,b) || vars.contains (b,a))

theorem initial_projected_alias_exact496 (s : State) (t : Table) (a b : Nat) :
    initialProjectedAliases496 s t a b = true ↔
      (directedBoundGraph496 s a b = true ∧ directedBoundGraph496 s b a = true) ∨
      (⟨a,.variable b⟩ : Equation) ∈ visible t ∨ (⟨b,.variable a⟩ : Equation) ∈ visible t := by
  simp only [initialProjectedAliases496,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,variable_pair_exact496]

theorem alias_graph_is_contained496 (s : State) (t : Table) :
    Contained (initialProjectedAliases496 s t) (aliasNames496 s t) := by
  intro a b seen
  have inVars (x y : Nat) (p : (x,y) ∈ visibleVariablePairs496 t) :
      x ∈ aliasNames496 s t ∧ y ∈ aliasNames496 s t :=
    ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x,y),p,by simp⟩),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x,y),p,by simp⟩)⟩
  rcases (initial_projected_alias_exact496 s t a b).mp seen with ⟨edge,_⟩|ab|ba
  · rw [directedBoundGraph496,FiniteClosure496.run_eq (bound_graph_is_contained496 s)] at edge
    have h := FiniteClosure496.close_contained (bound_graph_is_contained496 s)
        (boundNames496 s) a b edge
    exact ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩
  · exact inVars a b ((variable_pair_exact496 t a b).mpr ab)
  · exact (inVars b a ((variable_pair_exact496 t b a).mpr ba)).symm

def projectedAliasGraph496 (s : State) (t : Table) : Graph :=
  let edges := FiniteClosure496.run (aliasNames496 s t) (initialProjectedAliases496 s t)
  fun a b => decide (a = b) || edges a b

theorem projected_alias_graph_exact496 {s : State} {t : Table}
    (attached : Attached s t) (a b : Nat) :
    projectedAliasGraph496 s t a b = true ↔ Alias (restriction (support attached)) a b := by
  change (decide (a = b) || FiniteClosure496.run (aliasNames496 s t)
    (initialProjectedAliases496 s t) a b) = true ↔ _
  rw [Bool.or_eq_true,decide_eq_true_eq, FiniteClosure496.run_exact (alias_graph_is_contained496 s t)]
  constructor
  · rintro (rfl|path)
    · exact alias_refl a
    induction path with
    | step seen =>
      rcases (initial_projected_alias_exact496 s t _ _).mp seen with ⟨lo,hi⟩|fwd|bwd
      · exact .bounds ((check_directed_bound_exact496 s _ _).mp (.inr lo))
          ((check_directed_bound_exact496 s _ _).mp (.inr hi))
      · exact .forward ((visible_iff attached _).mpr fwd)
      · exact .backward ((visible_iff attached _).mpr bwd)
    | along _ _ first last => exact .trans first last
  · intro relate
    induction relate with
    | bounds lo hi =>
      rcases (check_directed_bound_exact496 s _ _).mpr lo with rfl|dir
      · exact .inl rfl
      rcases (check_directed_bound_exact496 s _ _).mpr hi with rfl|inv
      · exact .inl rfl
      exact .inr (.step ((initial_projected_alias_exact496 s t _ _).mpr (.inl ⟨dir,inv⟩)))
    | forward h =>
      exact .inr (.step ((initial_projected_alias_exact496 s t _ _).mpr (.inr (.inl ((visible_iff attached _).mp h)))))
    | backward h =>
      exact .inr (.step ((initial_projected_alias_exact496 s t _ _).mpr (.inr (.inr ((visible_iff attached _).mp h)))))
    | trans _ _ first last =>
      rcases first with rfl|first
      · exact last
      rcases last with rfl|last
      · exact .inr first
      · exact .inr (.along first last)

def checkProjectedConstructor496 (s : State) (t : Table) (site : Nat) : Bool :=
  let equivalent := projectedAliasGraph496 s t
  (visible t).any fun row => equivalent site row.left && (constructorTag row.right).isSome

theorem check_projected_constructor_exact496 {s : State} {t : Table}
    (attached : Attached s t) (site : Nat) :
    checkProjectedConstructor496 s t site = true ↔
      ∃ tag, Knows (restriction (support attached)) site tag := by
  rw [checkProjectedConstructor496,List.any_eq_true]
  constructor
  · rintro ⟨row,present,yes⟩
    obtain ⟨known,tagged⟩ := Bool.and_eq_true_iff.mp yes
    cases tagAt : constructorTag row.right with
    | none => simp [tagAt] at tagged
    | some tag => exact ⟨tag,row,(visible_iff attached _).mpr present,
        (projected_alias_graph_exact496 attached _ _).mp known,tagAt⟩
  · rintro ⟨tag,row,present,alias,tagged⟩
    exact ⟨row,(visible_iff attached _).mp present,Bool.and_eq_true_iff.mpr
      ⟨(projected_alias_graph_exact496 attached _ _).mpr alias,by simp [tagged]⟩⟩

theorem check_projected_constructor_false_iff_finite_receipt496 {s : State} {t : Table}
    (attached : Attached s t) (site : Nat) :
    checkProjectedConstructor496 s t site = false ↔
      ∃ w, checkFiniteProjectedUnknown496 s t site w = true := by
  rw [finite_projected_unknown_receipt_iff496 attached]
  constructor
  · intro no tag known
    have yes := (check_projected_constructor_exact496 attached site).mpr ⟨tag,known⟩
    rw [no] at yes
    cases yes
  · intro no
    cases seen : checkProjectedConstructor496 s t site
    · rfl
    · obtain ⟨tag,known⟩ := (check_projected_constructor_exact496 attached site).mp seen
      exact False.elim (no tag known)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
