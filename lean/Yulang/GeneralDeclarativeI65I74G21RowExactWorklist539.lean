import Yulang.GeneralDeclarativeI65I74G21RowFiniteUniverse539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open PresenceNormalForm (Atom)
open FiniteWorklist (Path reachable reachable_exact)

theorem finite_row_worklist_paths_decode_to_exact_atom_paths539
    {atoms : List (Atom Nat)} {cap : Nat} {a b : Fin cap}
    (path : Path (rowSuccessors539 atoms) a b) :
    RowReach539 atoms (rowPointOfCode539 a.val) (rowPointOfCode539 b.val) := by
  induction path with
  | nil => exact row_reach_reflexive539 _ _
  | cons step _ tail =>
    obtain ⟨_,edge⟩ := finite_row_graph_edge_is_an_actual_original_atom539.mp step
    exact row_reach_transitive539 (an_actual_unary_atom_is_a_reachability_step539 edge) tail

theorem exact_atom_paths_lift_into_every_finite_universe_covering_their_actual_names539
    {atoms : List (Atom Nat)} {cap : Nat}
    (bound : ∀ (ord : Nat) (a b : RowPoint539), atoms[ord]? = some (.rowLe a.term b.term) →
      b.code < cap)
    {a b : RowPoint539} {wire : List RowHop539}
    (path : ExactRowPath539 atoms a b wire) :
    ∀ (ha : a.code < cap) (hb : b.code < cap),
      Path (rowSuccessors539 atoms) ⟨a.code,ha⟩ ⟨b.code,hb⟩ := by
  induction path with
  | nil => intro ha hb; exact .nil _
  | @cons start mid finish ord trace edge _ ih =>
    intro ha hb
    have hmid := bound ord start mid edge
    refine .cons (middle:=⟨mid.code,hmid⟩) ?_ (ih hmid hb)
    apply finite_row_graph_edge_is_an_actual_original_atom539.mpr
    exact ⟨ord,by simpa using edge⟩

theorem computedRowStartBound539 (atoms : List (Atom Nat)) (a b : RowPoint539) :
    a.code < computedRowLimit539 atoms a b :=
  any_query_or_actual_row_endpoint_is_below_the_computed_limit539 (.inl rfl)

theorem computedRowFinishBound539 (atoms : List (Atom Nat)) (a b : RowPoint539) :
    b.code < computedRowLimit539 atoms a b :=
  any_query_or_actual_row_endpoint_is_below_the_computed_limit539 (.inr (.inl rfl))

def computeRowReach539 (atoms : List (Atom Nat)) (a b : RowPoint539) : Bool :=
  let cap := computedRowLimit539 atoms a b
  let start : Fin cap := ⟨a.code,computedRowStartBound539 atoms a b⟩
  let finish : Fin cap := ⟨b.code,computedRowFinishBound539 atoms a b⟩
  decide (finish ∈ reachable (rowSuccessors539 atoms) cap start)

theorem row_worklist_computes_all_actual_row_reachability_not_a_depth_prefix539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    computeRowReach539 atoms a b = true ↔ RowReach539 atoms a b := by
  let cap := computedRowLimit539 atoms a b
  let start : Fin cap := ⟨a.code,computedRowStartBound539 atoms a b⟩
  let finish : Fin cap := ⟨b.code,computedRowFinishBound539 atoms a b⟩
  have checked : finish ∈ reachable (rowSuccessors539 atoms) cap start ↔
      Path (rowSuccessors539 atoms) start finish :=
    reachable_exact _ cap (List.finRange cap) List.mem_finRange (by simp) start finish
  change (decide (finish ∈ reachable (rowSuccessors539 atoms) cap start) = true) ↔ _
  rw [decide_eq_true_eq,checked]
  constructor
  · intro path
    simpa [start,finish] using finite_row_worklist_paths_decode_to_exact_atom_paths539 path
  · rintro ⟨_,path⟩
    have bounds : ∀ (ord : Nat) (x y : RowPoint539), atoms[ord]? = some (.rowLe x.term y.term) → y.code < cap := by
      intro ord x y edge
      exact any_query_or_actual_row_endpoint_is_below_the_computed_limit539
        (.inr (.inr (.inr (actual_unary_row_edge_places_both_names_in_the_finite_universe539 edge).2)))
    exact exact_atom_paths_lift_into_every_finite_universe_covering_their_actual_names539
      bounds path (computedRowStartBound539 atoms a b) (computedRowFinishBound539 atoms a b)

def computeRowEntailment539 (atoms : List (Atom Nat)) (a b : RowPoint539) : Bool :=
  decide (a = .empty) || computeRowReach539 atoms a .empty || computeRowReach539 atoms a b

theorem row_worklist_inclusion_computes_the_exact_unary_row_consequence539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    computeRowEntailment539 atoms a b = true ↔ sealedRowEntails539 atoms a b := by
  simp [computeRowEntailment539,sealedRowEntails539,
    row_worklist_computes_all_actual_row_reachability_not_a_depth_prefix539,or_assoc]

def computeRowEqs539 (atoms : List (Atom Nat)) (a b : RowPoint539) : Bool :=
  computeRowEntailment539 atoms a b && computeRowEntailment539 atoms b a

theorem row_worklist_equality_exactly_matches_every_unary_row_slice_solution539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    computeRowEqs539 atoms a b = true ↔
      ∀ m, FitsUnaryRowSlice539 atoms m → rowPointUnder539 m a = rowPointUnder539 m b := by
  rw [all_fits_of_the_unary_slice_agree_iff_both_inclusions_are_entailed539]
  simp [computeRowEqs539,row_worklist_inclusion_computes_the_exact_unary_row_consequence539]

end Yulang.G21OriginalKind535
