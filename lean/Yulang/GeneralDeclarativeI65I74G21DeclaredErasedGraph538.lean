import Yulang.GeneralDeclarativeI65I74G21DeclaredGroundComparison538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Parameter Registry Declaration)
open CommonRoleRegularGraph (Graph Node)
open CommonRoleGraphBisimulation (observe)
open CommonRecursiveNominalIntervals (Argument Endpoint)

def ScopedDeclaredRegistry538 (g : SortedGraph537 n) (reg : Registry) : Prop :=
  ∀ i key edges, g i = .nominal key edges →
    ∃ decl, reg[key]? = some decl ∧ edges.map Prod.fst = decl.map Parameter.kind

def checkScopedRegistryCell538 (g : SortedGraph537 n) (reg : Registry) (i : Fin n) : Bool :=
  match g i with
  | .nominal key edges =>
    match reg[key]? with
    | some decl => decide (edges.map Prod.fst = decl.map Parameter.kind)
    | none => false
  | _ => true

def checkScopedDeclaredRegistry538 (g : SortedGraph537 n) (reg : Registry) : Bool :=
  (List.finRange n).all (checkScopedRegistryCell538 g reg)

theorem declared_registry_check_reads_actual_arity_and_ordered_kinds538
    (g : SortedGraph537 n) (reg : Registry) :
    checkScopedDeclaredRegistry538 g reg = true ↔ ScopedDeclaredRegistry538 g reg := by
  simp only [checkScopedDeclaredRegistry538,List.all_eq_true,List.mem_finRange,true_imp_iff,ScopedDeclaredRegistry538]
  apply forall_congr'
  intro i
  cases node : g i <;> simp [checkScopedRegistryCell538,node]
  case nominal key edges => cases reg[key]? <;> simp

def keptDeclaredChildren538 : Declaration → List (Kind × Fin n) → List (Fin n)
  | p::ps,a::as =>
    if p.variance = .unused then keptDeclaredChildren538 ps as
    else a.2 :: keptDeclaredChildren538 ps as
  | _,_ => []

def erasedDeclaredGraph538 (g : SortedGraph537 n) (reg : Registry) : Graph n := fun i =>
  match g i with
  | .nominal key edges =>
    match reg[key]? with
    | none => .unresolved
    | some decl => .nominal key (keptDeclaredChildren538 decl edges)
  | v => v.node

theorem declared_erased_graph_has_no_unresolved_vertices_when_both_checks_hold538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (declared : ScopedDeclaredRegistry538 g reg) (i : Fin n) :
    erasedDeclaredGraph538 g reg i ≠ .unresolved := by
  have bounded := closed i
  cases node : g i with
  | unresolved k =>
    rw [node] at bounded
    exact False.elim bounded
  | ground c => simp [erasedDeclaredGraph538,node,SortedNode537.node]
  | nominal key edges =>
    obtain ⟨decl,h,_⟩ := declared i key edges node
    simp [erasedDeclaredGraph538,node,h]

def quoteSortedEdge538 (valueAt : Fin n → Endpoint Nat) : Kind × Fin n → Argument Nat
  | (.value,i) => .inl (.point (valueAt i))
  | (.row,_) => .inr (.point .empty)

def quoteSortedPoint538 (g : SortedGraph537 n) : Nat → Fin n → Endpoint Nat
  | 0,_ => .ordinary (.base .unit)
  | d+1,i =>
    match g i with
    | .ground (.valueBase b) => .ordinary (.base b)
    | .nominal key edges => .nominal key (edges.map (quoteSortedEdge538 (quoteSortedPoint538 g d)))
    | _ => .ordinary (.base .unit)

theorem closed_rows_always_have_the_same_declared_erased_observation538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    {i j : Fin n} (hi : (g i).kind = .row) (hj : (g j).kind = .row) (d : Nat) :
    observe (erasedDeclaredGraph538 g reg) d i = observe (erasedDeclaredGraph538 g reg) d j := by
  cases d
  · rfl
  · simp [observe,erasedDeclaredGraph538,a_verified_row_vertex_is_an_empty_effect_ground538 closed hi,
        a_verified_row_vertex_is_an_empty_effect_ground538 closed hj]

end Yulang.G21OriginalKind535
