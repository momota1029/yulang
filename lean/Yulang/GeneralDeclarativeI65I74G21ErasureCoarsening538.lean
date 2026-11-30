import Yulang.GeneralDeclarativeI65I74G21DeclaredVsFullFixture538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Registry Declaration Parameter)
open CommonRoleGraphBisimulation (observe ObservationallyEqual)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem deleting_same_declared_slots_preserves_ordered_related_children538
    {R : Fin n → Fin n → Prop} {A : Type} {f : Fin n → A}
    (transfer : ∀ i j, R i j → f i = f j)
    (decl : Declaration) {as bs} (paired : SortedEdgeStep538 R as bs) :
    (keptDeclaredChildren538 decl as).map f = (keptDeclaredChildren538 decl bs).map f := by
  induction decl generalizing as bs with
  | nil => rfl
  | cons p ps ih =>
    cases as with
    | nil => cases bs <;> solve | rfl | exact False.elim paired
    | cons a as =>
      cases bs with
      | nil => exact False.elim paired
      | cons b bs =>
        obtain ⟨_,link,tail⟩ := paired
        by_cases skip : p.variance = .unused
        · simpa only [keptDeclaredChildren538,skip,ite_true] using ih tail
        · simp only [keptDeclaredChildren538,skip,ite_false,List.map_cons,List.cons.injEq]
          exact ⟨transfer _ _ link,ih tail⟩

theorem sorted_relations_survive_authoritative_declared_erasures538
    {g : SortedGraph537 n} {reg : Registry} {R : Fin n → Fin n → Prop}
    (registry : ScopedDeclaredRegistry538 g reg)
    (step : ∀ i j, R i j → SortedNodeStep538 g R i j) :
    ∀ d i j, R i j → observe (erasedDeclaredGraph538 g reg) d i =
      observe (erasedDeclaredGraph538 g reg) d j := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro i j pair
    have rule := step i j pair
    cases left : g i <;> cases right : g j <;> simp only [SortedNodeStep538,left,right] at rule
    all_goals try exact False.elim rule
    case ground.ground a b => simp [observe,erasedDeclaredGraph538,left,right,rule]
    case nominal.nominal k xs l ys =>
      obtain ⟨rfl,aligned⟩ := rule
      obtain ⟨decl,lookup,_⟩ := registry i k xs left
      have same := deleting_same_declared_slots_preserves_ordered_related_children538
        (f:=observe (erasedDeclaredGraph538 g reg) d) ih decl aligned
      simp [observe,erasedDeclaredGraph538,left,right,lookup,same]

theorem full_regular_equality_implies_declared_equality538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (registry : ScopedDeclaredRegistry538 g reg) {i j : Fin n}
    (vi : (g i).kind = .value) (vj : (g j).kind = .value)
    (full : CarrierVertexSame538 g i j) :
    EqualInAllDeclaredUnrolls538 g reg i j := by
  have related := (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed i j).mpr full
  apply (erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538 closed registry vi vj).mp
  intro d
  exact sorted_relations_survive_authoritative_declared_erasures538 registry
    (fun _ _ ok => every_exact_typed_graph_observation_pair_is_a_sorted_step538 closed ok) d i j related

theorem keep_declared_children_keeps_every_original_edge_when_no_slot_is_unused538
    (decl : Declaration) (es : List (Kind × Fin n))
    (ordered : es.map Prod.fst = decl.map Parameter.kind)
    (all : ∀ p ∈ decl, p.variance ≠ .unused) :
    keptDeclaredChildren538 decl es = es.map Prod.snd := by
  induction decl generalizing es with
  | nil => cases es <;> simp_all [keptDeclaredChildren538]
  | cons p ps ih =>
    cases es with
    | nil => simp at ordered
    | cons a as =>
      have tail := (List.cons.inj ordered).2
      simp [keptDeclaredChildren538,all p (by simp),ih as tail (fun p hp => all p (by simp [hp]))]

def AllDeclaredEdgesUsed538 (g : SortedGraph537 n) (reg : Registry) : Prop :=
  ∀ i key edges decl, g i = .nominal key edges → reg[key]? = some decl →
    ∀ p ∈ decl, p.variance ≠ .unused

theorem when_every_slot_is_used_erased_graph_is_literally_the_original_sorted_graph538
    {g : SortedGraph537 n} {reg : Registry}
    (registry : ScopedDeclaredRegistry538 g reg) (all : AllDeclaredEdgesUsed538 g reg) :
    erasedDeclaredGraph538 g reg = sortedToGraph537 g := by
  funext i
  cases node : g i
  all_goals try rfl
  case nominal key edges =>
    obtain ⟨decl,found,ordered⟩ := registry i key edges node
    have keep := keep_declared_children_keeps_every_original_edge_when_no_slot_is_unused538 decl edges ordered
      (all i key edges decl node found)
    simp [erasedDeclaredGraph538,sortedToGraph537,node,found,keep,SortedNode537.node]
  all_goals simp [erasedDeclaredGraph538,sortedToGraph537,node]

theorem full_and_declared_source_replay_agree_on_each_certificate_when_all_slots_are_used538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    (ready : IndependentNativeTable537 s pos table wires)
    (all : AllDeclaredEdgesUsed538 (fun i => (table i).label) s.modes)
    (root : Fin n) (value : (table root).label.kind = .value) {k : Nat} (w : Wire n k) :
    replayDeclaredUnroll538 s pos table wires s.modes root w = replayNativeTable537 s pos table wires root w := by
  have bits := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mpr ready
  have reg := independent_native_table_supplies_its_exact_state_registry_at_every_parent538 ready
  have valid := (declared_registry_check_reads_actual_arity_and_ordered_kinds538 _ _).mpr reg
  have graphs := when_every_slot_is_used_erased_graph_is_literally_the_original_sorted_graph538 reg all
  simp [replayDeclaredUnroll538,replayNativeTable537,valid,bits,value,graphs,GraphTable537.graph]

end Yulang.G21OriginalKind535
