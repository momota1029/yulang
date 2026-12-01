import Yulang.GeneralDeclarativeI65I74G21FixedRowsUniversalGraph545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open CommonDeclaredNominalInspection (Kind)

abbrev VertexPair (n : Nat) := Fin n × Fin n

def pairChildren : List (Kind × Fin n) → List (Kind × Fin n) → Option (List (VertexPair n))
  | [],[] => some []
  | a::as,b::bs =>
    if a.1 = b.1 then (pairChildren as bs).map ((a.2,b.2)::·) else none
  | _,_ => none

theorem aligned_children_are_exactly_the_old_sorted_edge_step
    (r : Fin n → Fin n → Prop) (as bs : List (Kind × Fin n)) :
    SortedEdgeStep538 r as bs ↔
      ∃ ps, pairChildren as bs = some ps ∧ ∀ p ∈ ps, r p.1 p.2 := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp [pairChildren,SortedEdgeStep538]
  | cons a as ih =>
    cases bs with
    | nil => simp [pairChildren,SortedEdgeStep538]
    | cons b bs =>
      by_cases eq : a.1 = b.1
      · simp only [pairChildren,SortedEdgeStep538,eq,true_and]
        constructor
        · rintro ⟨head,tail⟩
          obtain ⟨ps,read,all⟩ := (ih _).mp tail
          refine ⟨(a.2,b.2)::ps,by simp [read],?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl|h
          · exact head
          · exact all p h
        · rintro ⟨ps,ready,all⟩
          obtain ⟨t,read,same⟩ := Option.map_eq_some_iff.mp ready
          subst ps
          exact ⟨all _ (List.Mem.head _),(ih _).mpr ⟨t,read,fun p hp => all p (List.Mem.tail _ hp)⟩⟩
      · simp [pairChildren,SortedEdgeStep538,eq]

inductive Alignment (n : Nat) where
  | clash
  | rows (a b : Nat)
  | equalShape (ps : List (VertexPair n))

def checkPair (table : RowAwareTable539 n) (p : VertexPair n) : Alignment n :=
  match (table p.1).label,(table p.2).label with
  | .base b,.base c => if b = c then .equalShape [] else .clash
  | .namedRow a,.namedRow b => .rows a b
  | .nominal key as,.nominal other bs =>
    if key = other then
      match pairChildren as bs with
      | some ps => .equalShape ps
      | none => .clash
    else .clash
  | _,_ => .clash

def localDemand (test : Alignment n) (r : RowAssignment539) (rel : Fin n → Fin n → Prop) : Prop :=
  match test with
  | .clash => False
  | .rows a b => r a = r b
  | .equalShape ps => ∀ p ∈ ps, rel p.1 p.2

theorem local_pair_check_is_exact_for_the_kind_and_payload_of_the_old_carrier
    (table : RowAwareTable539 n) (r : RowAssignment539) (rel : Fin n → Fin n → Prop) (p : VertexPair n) :
    localDemand (checkPair table p) r rel ↔ RowAwareNext539 table r rel p.1 p.2 := by
  cases hi : (table p.1).label <;> cases hj : (table p.2).label
  all_goals simp only [checkPair,RowAwareNext539,hi,hj,localDemand]
  all_goals try rfl
  case base.base a b =>
    by_cases h : a = b <;> simp [h]
  case nominal.nominal a as b bs =>
    by_cases eq : a = b
    · simp only [eq,true_and]
      rw [aligned_children_are_exactly_the_old_sorted_edge_step rel]
      cases read : pairChildren as bs <;> simp
    · simp [eq]

def pairEdges (table : RowAwareTable539 n) (p : VertexPair n) : List (VertexPair n) :=
  match checkPair table p with
  | .equalShape ps => ps
  | _ => []

def pairRows (table : RowAwareTable539 n) (p : VertexPair n) : Option (Nat × Nat) :=
  match checkPair table p with
  | .rows a b => some (a,b)
  | _ => none

def pairNotClash (table : RowAwareTable539 n) (p : VertexPair n) : Bool :=
  match checkPair table p with
  | .clash => false
  | _ => true

def allPairs (n : Nat) : List (VertexPair n) :=
  (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x,y)))

theorem all_pairs_contain_each_ordered_vertex_pair (p : VertexPair n) : p ∈ allPairs n :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

def inspectedPairs (table : RowAwareTable539 n) (root : VertexPair n) : List (VertexPair n) :=
  FiniteWorklist.reachable (pairEdges table) (allPairs n).length root

theorem each_inspected_pair_is_exactly_reachable_in_the_ordered_child_comparison
    (table : RowAwareTable539 n) (root p : VertexPair n) :
    p ∈ inspectedPairs table root ↔ FiniteWorklist.Path (pairEdges table) root p :=
  FiniteWorklist.reachable_exact _ _ (allPairs n) all_pairs_contain_each_ordered_vertex_pair (Nat.le_refl _) _ _

def alignmentRows (table : RowAwareTable539 n) (root : VertexPair n) : Option (List (Nat × Nat)) :=
  let seen := inspectedPairs table root
  if seen.all (pairNotClash table) then some (seen.filterMap (pairRows table)) else none

end Yulang.G21OriginalKind535.FixedEffect545
