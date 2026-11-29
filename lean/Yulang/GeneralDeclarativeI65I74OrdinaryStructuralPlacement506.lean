import Yulang.GeneralDeclarativeI65I74OriginalIndexedPathTable506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessBound349 (Path check sound)
open OpenTail414 (boundNames496 initialBounds496 directedBoundGraph496 bound_graph_is_contained496
  check_directed_bound_exact496)
open OpenTail414.FiniteClosure496 (run_eq close_contained)

theorem a_lexical_key_of_an_old_checked_path_lies_in_finite_original_support506
    (s : GeneralDeclarativeHead320.State) (a b : Nat) (path : Path)
    (accepted : check s a b path = true) : b ∈ a :: boundNames496 s := by
  rcases (check_directed_bound_exact496 s a b).mpr (sound accepted) with rfl | edge
  · exact List.mem_cons_self
  unfold directedBoundGraph496 at edge
  rw [run_eq (bound_graph_is_contained496 s)] at edge
  exact List.mem_cons_of_mem _ ((close_contained (bound_graph_is_contained496 s) (boundNames496 s)
    a b edge).2)

def captureWireAlternatives506 (s : GeneralDeclarativeHead320.State) (name : Nat) : List G06ReadWire499 :=
  let table := originalIndexedBoundTable506 s
  let get := fun a b => if a=b then some (Path.refl a) else lookupIndexedPath506 table a b
  (name :: boundNames496 s).eraseDups.filterMap fun lexical => do
    let forward ← get name lexical
    let backward ← get lexical name
    pure (.capture forward backward)

theorem a_variable_read_can_use_an_enumerated_old_path_pair506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (name binder : Nat)
    (forward backward : Path)
    (accepted : checkG06Read499 s c m name (.variable binder) (.capture forward backward) = true) :
    ∃ w ∈ captureWireAlternatives506 s name,
      checkG06Read499 s c m name (.variable binder) w = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp accepted
  let key := byMode (c binder) m
  have support := a_lexical_key_of_an_old_checked_path_lies_in_finite_original_support506
    s name key forward left
  have existsOne (a b : Nat) (p : Path) (h : check s a b p = true) :
      ∃ q, readOriginalIndexedBoundPath506 s a b = some q := by
    have yes : (readOriginalIndexedBoundPath506 s a b).isSome = true := by
      rw [read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506]
      exact (OpenTail414.check_direct_bound_bool_exact496 s a b).mpr (sound h)
    cases result : readOriginalIndexedBoundPath506 s a b with
    | none => simp [result] at yes
    | some q => exact ⟨q,rfl⟩
  obtain ⟨u,gotU⟩ := existsOne name key forward left
  obtain ⟨v,gotV⟩ := existsOne key name backward right
  refine ⟨.capture u v,List.mem_filterMap.mpr ⟨key,List.mem_eraseDups.mpr support,?_⟩,?_⟩
  · change (do
      let f ← readOriginalIndexedBoundPath506 s name key
      let g ← readOriginalIndexedBoundPath506 s key name
      pure (G06ReadWire499.capture f g)) = some (.capture u v)
    simp [gotU,gotV,Bind.bind,Option.bind]
  · exact Bool.and_eq_true_iff.mpr
      ⟨returned_original_indexed_bound_is_an_actual_old_wire_path506 s name key gotU,
       returned_original_indexed_bound_is_an_actual_old_wire_path506 s key name gotV⟩

/-- Only physically present equations at the given root name participate. -/
def structuralPhysicalPlacements506 {A : Type} (s : GeneralDeclarativeHead320.State) (name : Nat)
    (decode : Expr → Option A) : List (Nat × A) :=
  (List.range s.equations.length).filterMap fun row => do
    let eq ← s.equations[row]?
    if eq.left = name then (decode eq.right).map (row,·) else none

theorem a_checked_original_row_appears_at_its_actual_structural_placement506
    {A : Type} (s : GeneralDeclarativeHead320.State) (row name : Nat) (rhs : Expr)
    (decode : Expr → Option A) (result : A) (entered : decode rhs = some result)
    (yes : checkG06ReadRow499 s row name rhs = true) :
    (row,result) ∈ structuralPhysicalPlacements506 s name decode := by
  have stored := checked_g06_read_row_at_exact_index499.mp yes
  refine List.mem_filterMap.mpr ⟨row,List.mem_range.mpr ((List.getElem?_eq_some_iff.mp stored).1),?_⟩
  simp [stored,entered,Bind.bind,Option.bind]

def structuralUnaryChild506 (expected : Nat) : Expr → Option Nat
  | .variant tag (.variable n) => if expected=tag then some n else none
  | _ => none

def structuralBinaryChildren506 (recordLabel : Option Nat) : Expr → Option (Nat × Nat)
  | .record label (.variable a) (.variable b) => if recordLabel=some label then some (a,b) else none
  | .join (.variable a) (.variable b) => if recordLabel=none then some (a,b) else none
  | _ => none

def structuralVariableNames506 : List Expr → Option (List Nat)
  | [] => some []
  | .variable n::es => (structuralVariableNames506 es).map (n::·)
  | _ => none

theorem stored_application_variable_sequence_is_recovered_in_its_exact_order506
    (ns : List Nat) : structuralVariableNames506 (ns.map Expr.variable) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [structuralVariableNames506,ih]

def structuralApplicationChildren506 (code rhs : Expr) : Option (List Nat) :=
  match code,rhs with
  | .primitive a _,.primitive b es => if a=b then structuralVariableNames506 es else none
  | .nominal a _,.nominal b es => if a=b then structuralVariableNames506 es else none
  | _,_ => none

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
