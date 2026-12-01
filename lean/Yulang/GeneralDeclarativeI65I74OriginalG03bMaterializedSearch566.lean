import Yulang.GeneralDeclarativeI65I74OriginalG03bFiniteReturnSearch566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566

/-- The endpoint table is passed as data between rounds. This avoids
rebuilding the previous matrix when a lowered function is applied later. -/
structure Materialized (V W : Type) where
  rows : List ((V × V) × Option (List W))

def Materialized.lookup {V W : Type} [DecidableEq V]
    (t : Materialized V W) (a b : V) : Option (List W) :=
  ((t.rows.find? (fun row => decide (row.1 = (a,b)))).map Prod.snd).join

def materialize {V W : Type} (nodes : List V) (get : WitnessLookup V W) : Materialized V W :=
  ⟨nodes.flatMap (fun a => nodes.map (fun b => ((a,b),get a b)))⟩

theorem materialize_lookup {V W : Type} [DecidableEq V] (nodes : List V)
    (get : WitnessLookup V W) {a b : V} (left : a ∈ nodes) (right : b ∈ nodes) :
    (materialize nodes get).lookup a b = get a b :=
  stored_correct nodes get left right

def explicitTables {V W : Type} [DecidableEq V]
    (nodes : List V) (get : WitnessLookup V W) : List V → Materialized V W
  | [] => materialize nodes get
  | x::xs =>
    let preceding := explicitTables nodes get xs
    materialize nodes (eliminate preceding.lookup x)

theorem explicitTables_correct {V W : Type} [DecidableEq V]
    (nodes : List V) (get : WitnessLookup V W) (inner : List V)
    (support : ∀ x ∈ inner, x ∈ nodes) (a b : V) (left : a ∈ nodes) (right : b ∈ nodes) :
    (explicitTables nodes get inner).lookup a b = formulas get inner a b := by
  induction inner generalizing a b with
  | nil => exact materialize_lookup nodes get left right
  | cons x xs ih =>
    have pivot := support x List.mem_cons_self
    have tail : ∀ y ∈ xs, y ∈ nodes := fun y h => support y (List.mem_cons_of_mem _ h)
    change (materialize nodes (eliminate (explicitTables nodes get xs).lookup x)).lookup a b =
      eliminate (formulas get xs) x a b
    rw [materialize_lookup nodes _ left right]
    simp only [eliminate,ih tail a b left right,ih tail a x left pivot,ih tail x b pivot right]

theorem formulas_congr_on {V W : Type} (nodes inner : List V) (get other : WitnessLookup V W)
    (support : ∀ x ∈ inner, x ∈ nodes)
    (same : ∀ a b, a ∈ nodes → b ∈ nodes → get a b = other a b)
    (a b : V) (left : a ∈ nodes) (right : b ∈ nodes) :
    formulas get inner a b = formulas other inner a b := by
  induction inner generalizing a b with
  | nil => exact same a b left right
  | cons x xs ih =>
    have pivot := support x List.mem_cons_self
    have tail : ∀ y ∈ xs, y ∈ nodes := fun y h => support y (List.mem_cons_of_mem _ h)
    change eliminate (formulas get xs) x a b = eliminate (formulas other xs) x a b
    simp only [eliminate,ih tail a b left right,ih tail a x left pivot,ih tail x b pivot right]

def buildBoundTable (g : FreshAfterGraph565) (root : Nat) : Materialized Nat Nat :=
  let nodes := searchNodes g root
  explicitTables nodes (boundSeed g) nodes

theorem buildBoundTable_matches (g : FreshAfterGraph565) (root a b : Nat)
    (left : a ∈ searchNodes g root) (right : b ∈ searchNodes g root) :
    (buildBoundTable g root).lookup a b = planBounds g root a b := by
  rw [buildBoundTable,explicitTables_correct _ _ _ (fun _ h => h) _ _ left right,
    planBounds,tabled_correct _ _ _ (fun _ h => h) _ _ left right]

theorem raw_mem_of_lifted (g : FreshAfterGraph565) (root : Nat) (a : FlagNode)
    (left : a ∈ liftedNodes g root) : a.1 ∈ searchNodes g root := by
  obtain ⟨n,h,e⟩ := List.mem_flatMap.mp left
  rcases List.mem_cons.mp e with rfl|rest
  · exact h
  · have eq := List.mem_singleton.mp rest
    subst a
    exact h

def buildReturnTable (g : FreshAfterGraph565) (root : Nat) : Materialized FlagNode ReturnHop565 :=
  let nodes := liftedNodes g root
  let bounds := buildBoundTable g root
  explicitTables nodes (returnSeed g bounds.lookup) nodes

theorem buildReturnTable_matches (g : FreshAfterGraph565) (root : Nat) (a b : FlagNode)
    (left : a ∈ liftedNodes g root) (right : b ∈ liftedNodes g root) :
    (buildReturnTable g root).lookup a b = planLiftedReturns g root a b := by
  rw [buildReturnTable,explicitTables_correct _ _ _ (fun _ h => h) _ _ left right,
    planLiftedReturns,tabled_correct _ _ _ (fun _ h => h) _ _ left right]
  apply formulas_congr_on (liftedNodes g root) _ _ _ (fun _ h => h) _ _ _ left right
  intro x y hx hy
  have atX := raw_mem_of_lifted g root x hx
  have atY := raw_mem_of_lifted g root y hy
  simp [returnSeed,seedCandidates, buildBoundTable_matches g root _ _ atX atY,
    buildBoundTable_matches g root _ _ atY atX]

def findOriginalPositiveMaterialized566 (g : FreshAfterGraph565) (i : Nat) : Option (List ReturnHop565) := do
  let root ← readOriginalRoot566 g i
  let table := buildReturnTable g root
  let wire ← table.lookup (root,false) (root,true)
  if checkOriginalReturn566 g i wire = true then some wire else none

theorem findOriginalPositiveMaterialized566_matches (g : FreshAfterGraph565) (i : Nat) :
    findOriginalPositiveMaterialized566 g i = findOriginalPositive566 g i := by
  unfold findOriginalPositiveMaterialized566 findOriginalPositive566
  cases readOriginalRoot566 g i with
  | none => rfl
  | some root =>
    have h := root_searchNodes g root
    have eq := buildReturnTable_matches g root (root,false) (root,true)
      (liftedNodes_mem g root root false h) (liftedNodes_mem g root root true h)
    change ((buildReturnTable g root).lookup (root,false) (root,true)).bind _ =
      (planLiftedReturns g root (root,false) (root,true)).bind _
    rw [eq]

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
