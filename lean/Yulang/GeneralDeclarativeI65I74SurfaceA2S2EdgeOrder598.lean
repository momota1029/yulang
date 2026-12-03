import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Slots598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located returned rhsType itemType)
open S1.Frame597

private theorem flatMap_agrees {α β : Type} (xs : List α) {u v : α → List β}
    (agree : ∀ a ∈ xs, u a = v a) : xs.flatMap u = xs.flatMap v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,agree x (List.mem_cons_self ..),
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

private theorem flatMap_pull_filterMap {α β γ : Type} (xs : List α)
    (u : α → Option β) (v : β → List γ) :
    (xs.filterMap u).flatMap v = xs.flatMap (fun x => ((u x).map v).getD []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : u x <;> simp [h,ih]

private theorem filterMap_as_singleton_flatMap {α β : Type} (xs : List α) (u : α → Option β) :
    xs.filterMap u = xs.flatMap fun x => (u x).toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : u x <;> simp [h,ih]

private theorem ordered_zip_positions {α β : Type} (xs : List α) (k : Nat) (g : α × Nat → List β) :
    (xs.zipIdx k).flatMap g =
      (List.range xs.length).flatMap (fun i => (xs[i]?.map fun a => g (a,k+i)).getD []) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.length_cons,List.range_succ_eq_map]
    simp only [List.flatMap_cons,List.flatMap_map,List.getElem?_cons_zero,Nat.add_zero,Option.map_some,Option.getD_some,ih]
    congr 1
    apply flatMap_agrees
    intro i _
    simp only [List.getElem?_cons_succ]
    rw [show k+1+i = k+(i+1) by omega]

private def authoredAliasAt (f : File) (q : Nat) (c : Call) (i : Nat) : List (Nat × Nat) :=
  match c.operand,I116.authoredRecAt f i with
  | .recCall n _,some r => if r.name = n then
      [(returned i,itemType q),(itemType q,returned i)] else []
  | _,_ => []

private theorem full_index_scan_with_earlier_guard {α : Type} (len q : Nat) (u : Nat → List α)
    (small : q ≤ len) :
    (List.range len).flatMap (fun i => if i < q then u i else []) = (List.range q).flatMap u := by
  have cut : len = q + (len-q) := by omega
  have rangeSplit : List.range len = List.range q ++ (List.range (len-q)).map (q + ·) :=
    (congrArg List.range cut).trans List.range_add
  rw [rangeSplit,List.flatMap_append]
  have old : (List.range q).flatMap (fun i => if i < q then u i else []) =
      (List.range q).flatMap u := by
    exact flatMap_agrees _ (fun i h => ite_eq_left (List.mem_range.mp h))
  have later : ((List.range (len-q)).map (q + ·)).flatMap (fun i => if i < q then u i else []) =
      [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ite_eq_right (by omega)
  rw [old,later,List.append_nil]

private theorem rhs_interval_block_has_its_exact_original_order (f : File) :
    ((f.rows.zipIdx.filterMap recursiveAt).map fun (i,_) => (rhsType i,returned i)) =
    (List.range f.rows.length).filterMap (fun i =>
      (I116.authoredRecAt f i).map fun _ => (rhsType i,returned i)) := by
  rw [List.map_eq_flatMap,flatMap_pull_filterMap,ordered_zip_positions]
  simp only [Nat.zero_add,filterMap_as_singleton_flatMap]
  apply flatMap_agrees
  intro i _
  cases h : f.rows[i]? with
  | none => simp [I116.authoredRecAt,h]
  | some a => cases v : a.value <;> simp [I116.authoredRecAt,h,v,recursiveAt]

private theorem alias_interval_block_has_exact_order_of_earlier_written_calls
    (f : File) (q : Nat) (c : Call) (small : q ≤ f.rows.length) :
    (f.rows.zipIdx.filterMap recursiveAt).flatMap (transferEdges q c.operand) =
      (List.range q).flatMap (authoredAliasAt f q c) := by
  rw [flatMap_pull_filterMap,ordered_zip_positions,← full_index_scan_with_earlier_guard _ _ _ small]
  simp only [Nat.zero_add]
  apply flatMap_agrees
  intro i _
  cases h : f.rows[i]? with
  | none => simp [authoredAliasAt,I116.authoredRecAt,h]
  | some a =>
    cases v : a.value <;> simp [authoredAliasAt,I116.authoredRecAt,h,v,recursiveAt]
    next d =>
      cases o : c.operand <;> by_cases lt : i < q <;> simp [transferEdges,lt]

/-- The whole interval list, not merely its members, is in the referenced
order. An intervening or later recursive declaration contributes its own
one-way RHS constraint in place, and contributes no alias unless a call
really names that earlier declaration. -/
theorem interval_edges_implement_independent_full_original_order
    (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call)
    (call : CallAt p.file q c) :
    (makePrefix p q s c).edges = sourceEdges p.file q c := by
  change ((p.file.rows.zipIdx.filterMap recursiveAt).map fun (i,_) => (rhsType i,returned i)) ++
      (p.file.rows.zipIdx.filterMap recursiveAt).flatMap (transferEdges q c.operand) = _
  rw [rhs_interval_block_has_its_exact_original_order,
    alias_interval_block_has_exact_order_of_earlier_written_calls _ _ _
      (Nat.le_of_lt (call_at_bounds_original_ordinal call))]
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
