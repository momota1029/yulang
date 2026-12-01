import Yulang.GeneralDeclarativeI65I74G21NonemptyActualRowFixture539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open PresenceNormalForm (Atom)
open FiniteWorklist (Path reachable reachable_exact)

def RowPoint539.code : RowPoint539 → Nat
  | .empty => 0
  | .named n => n+1

def rowPointOfCode539 : Nat → RowPoint539
  | 0 => .empty
  | n+1 => .named n

@[simp] theorem row_point_roundtrip539 (p : RowPoint539) :
    rowPointOfCode539 p.code = p := by cases p <;> rfl

@[simp] theorem row_code_roundtrip539 (n : Nat) :
    (rowPointOfCode539 n).code = n := by cases n <;> rfl

def rowEndpoints539 (atoms : List (Atom Nat)) : List RowPoint539 :=
  (atoms.filterMap readActualRowAtom539).flatMap fun (a,b) => [a,b]

def computedRowLimit539 (atoms : List (Atom Nat)) (start finish : RowPoint539) : Nat :=
  ((start::finish::RowPoint539.empty::rowEndpoints539 atoms).map RowPoint539.code).foldr max 0 + 1

private theorem listed_code_le_the_fold_bound539 {xs : List Nat} {v : Nat} (present : v ∈ xs) :
    v ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases present
  | cons x rest ih =>
    rcases List.mem_cons.mp present with rfl|member
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

def InComputedRowSet539 (atoms : List (Atom Nat)) (start finish p : RowPoint539) : Prop :=
  p = start ∨ p = finish ∨ p = .empty ∨ p ∈ rowEndpoints539 atoms

theorem any_query_or_actual_row_endpoint_is_below_the_computed_limit539
    {atoms : List (Atom Nat)} {start finish p : RowPoint539}
    (member : InComputedRowSet539 atoms start finish p) :
    p.code < computedRowLimit539 atoms start finish := by
  have exact : p ∈ start::finish::.empty::rowEndpoints539 atoms := by
    simpa [InComputedRowSet539] using member
  exact Nat.lt_succ_of_le (listed_code_le_the_fold_bound539 (List.mem_map.mpr ⟨p,exact,rfl⟩))

theorem actual_unary_row_edge_places_both_names_in_the_finite_universe539
    {atoms : List (Atom Nat)} {ord : Nat} {x y : RowPoint539}
    (h : atoms[ord]? = some (.rowLe x.term y.term)) :
    x ∈ rowEndpoints539 atoms ∧ y ∈ rowEndpoints539 atoms := by
  have decoded : readActualRowAtom539 (.rowLe x.term y.term) = some (x,y) :=
    read_row_atom_preserves_direction_kind_and_full_point_shape539.mpr rfl
  have listed : (x,y) ∈ atoms.filterMap readActualRowAtom539 :=
    List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? h,decoded⟩
  exact ⟨List.mem_flatMap.mpr ⟨(x,y),listed,by simp⟩,List.mem_flatMap.mpr ⟨(x,y),listed,by simp⟩⟩

def rowSuccessors539 (atoms : List (Atom Nat)) {cap : Nat} (x : Fin cap) : List (Fin cap) :=
  (atoms.filterMap readActualRowAtom539).filterMap fun pair =>
    if pair.1.code = x.val then
      if inRange : pair.2.code < cap then some ⟨pair.2.code,inRange⟩ else none
    else none

theorem finite_row_graph_edge_is_an_actual_original_atom539
    {atoms : List (Atom Nat)} {cap : Nat} {a b : Fin cap} :
    b ∈ rowSuccessors539 atoms a ↔
      ∃ (ord : Nat), atoms[ord]? = some (.rowLe (rowPointOfCode539 a.val).term (rowPointOfCode539 b.val).term) := by
  constructor
  · intro present
    obtain ⟨⟨u,v⟩,read,checked⟩ := List.mem_filterMap.mp present
    obtain ⟨atom,shown,kind⟩ := List.mem_filterMap.mp read
    obtain ⟨ord,index⟩ := List.getElem?_of_mem shown
    simp only at checked
    split at checked
    · rename_i same
      split at checked
      · have q : v.code = b.val := congrArg Fin.val (Option.some.inj checked)
        have left : u = rowPointOfCode539 a.val := by rw [←same,row_point_roundtrip539]
        have right : v = rowPointOfCode539 b.val := by rw [←q,row_point_roundtrip539]
        rw [←left,←right]
        exact ⟨ord,index.trans (congrArg some (read_row_atom_preserves_direction_kind_and_full_point_shape539.mp kind))⟩
      · cases checked
    · cases checked
  · rintro ⟨ord,h⟩
    let p := rowPointOfCode539 a.val
    let q := rowPointOfCode539 b.val
    have listed : (p,q) ∈ atoms.filterMap readActualRowAtom539 :=
      List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? h,
        read_row_atom_preserves_direction_kind_and_full_point_shape539.mpr rfl⟩
    apply List.mem_filterMap.mpr
    refine ⟨(p,q),listed,?_⟩
    simp only [p,q,row_code_roundtrip539,ite_true]
    simp [b.isLt]

end Yulang.G21OriginalKind535
