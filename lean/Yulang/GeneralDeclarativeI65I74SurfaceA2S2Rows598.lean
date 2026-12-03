import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Goal598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located RecBinder returned rhsType receiverType itemType RootRow NamedItemRow RecRhsRow)
open S1.Frame597

private theorem filterMap_agree {α β : Type} (xs : List α) {u v : α → Option β}
    (eq : ∀ x ∈ xs, u x = v x) : xs.filterMap u = xs.filterMap v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,eq x (List.mem_cons_self ..),
      ih (fun a ha => eq a (List.mem_cons_of_mem _ ha))]

private theorem zip_scan_offset {α : Type} (xs : List α) (k : Nat) :
    xs.zipIdx k = (List.range xs.length).filterMap (fun i => xs[i]?.map (·,k+i)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simp only [List.getElem?_cons_zero,Option.map_some,Nat.add_zero,ih]
    congr 1
    apply filterMap_agree
    intro i _
    simp only [Function.comp_def,List.getElem?_cons_succ]
    rw [show k+1+i = k+(i+1) by omega]

private theorem zip_scan_by_original_index {α : Type} (xs : List α) :
    xs.zipIdx = (List.range xs.length).filterMap (fun i => xs[i]?.map (·,i)) := by
  simpa only [Nat.zero_add] using zip_scan_offset xs 0

theorem recursive_scan_has_exact_written_origin {f : File} {i : Nat} {r : RecBinder} :
    (i,r) ∈ f.rows.zipIdx.filterMap recursiveAt ↔ OriginRec f i r := by
  constructor
  · intro h
    obtain ⟨⟨s,j⟩,hm,eq⟩ := List.mem_filterMap.mp h
    have get := List.mem_zipIdx_iff_getElem?.mp hm
    cases hv : s.value <;> simp [recursiveAt,hv] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨s,_,get,hv,rfl⟩
  · rintro ⟨s,d,get,isRec,rfl⟩
    exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr get,
      by simp [recursiveAt,isRec]⟩

private theorem named_equations_in_source_order (f : File) (q : Nat) (c : Call) :
    ((f.rows.zipIdx.filterMap (writtenItem q c.operand)).map OrdinaryOrigin.equation) =
      I116.authoredNamedRows f q c := by
  rw [List.map_filterMap,zip_scan_by_original_index,List.filterMap_filterMap]
  cases hc : c.operand with
  | variant n t =>
    simp only [I116.authoredNamedRows,I116.positions,hc]
    apply filterMap_agree
    intro i _
    cases h : f.rows[i]? with
    | none => rfl
    | some r =>
      cases hv : r.value <;> simp [writtenItem,hv,OrdinaryOrigin.equation]
      next en et =>
        by_cases eq : en = n ∧ et = t
        · obtain ⟨rfl,rfl⟩ := eq
          simp
        · simp [eq]
          intro e₁ e₂
          exact eq ⟨e₁.symm,e₂.symm⟩
  | recCall n a => simp [I116.authoredNamedRows,writtenItem,hc]

private theorem recursive_equations_in_source_order (f : File) :
    ((f.rows.zipIdx.filterMap recursiveAt).map fun (i,r) =>
      OrdinaryOrigin.equation (.recursiveRhs i r)) =
    (I116.positions f).filterMap (fun i => (I116.authoredRecAt f i).map (RecRhsRow i)) := by
  rw [List.map_filterMap,zip_scan_by_original_index,List.filterMap_filterMap]
  apply filterMap_agree
  intro i _
  cases h : f.rows[i]? with
  | none => simp [I116.authoredRecAt,h]
  | some r => cases hv : r.value <;>
      simp [I116.authoredRecAt,h,hv,recursiveAt,OrdinaryOrigin.equation]

theorem logical_equations_implement_independent_original_order
    (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) :
    (makePrefix p q s c).equations = I116.authoredBaseRows p.file q c := by
  simp only [makePrefix,Prefix.equations,List.map_cons,OrdinaryOrigin.equation,
    List.map_append,I116.authoredBaseRows]
  rw [named_equations_in_source_order,List.map_map]
  congr 2
  exact recursive_equations_in_source_order p.file

theorem ordinary_origins_implement_independent_original_order
    (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) :
    (makePrefix p q s c).rows =
      .root q (c.span s.span) :: (sourceItemOrigins p.file q c ++ sourceRecOrigins p.file) := by
  simp only [makePrefix,List.cons.injEq,true_and]
  congr 1
  · rw [zip_scan_by_original_index,List.filterMap_filterMap]
    cases h : c.operand <;> simp only [sourceItemOrigins,h]
    · apply filterMap_agree
      intro i _
      cases hr : p.file.rows[i]? with
      | none => simp
      | some r =>
        cases hv : r.value <;> simp [writtenItem,hv]
        next en et => simp [eq_comm]
    · simp [writtenItem]
  · rw [List.map_filterMap,zip_scan_by_original_index,List.filterMap_filterMap]
    apply filterMap_agree
    intro i _
    cases h : p.file.rows[i]? with
    | none => simp [I116.authoredRecAt,h]
    | some r => cases hv : r.value <;>
        simp [I116.authoredRecAt,h,hv,recursiveAt]

theorem ordinary_edges_match_written_one_way_recursion_and_item_aliases
    (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) (e : Nat × Nat) :
    e ∈ (makePrefix p q s c).edges ↔ BaseInterval p.file q c e := by
  simp only [makePrefix,List.mem_append,List.mem_map,List.mem_flatMap,BaseInterval]
  constructor
  · intro hit
    rcases hit with ⟨⟨i,r⟩,hr,eq⟩ | ⟨⟨i,r⟩,hr,eq⟩
    · exact Or.inl ⟨i,r,recursive_scan_has_exact_written_origin.mp hr,eq.symm⟩
    · cases hc : c.operand with
      | variant n tag => simp [transferEdges,hc] at eq
      | recCall n a =>
        by_cases ok : i < q ∧ r.name = n
        · have which : e = (returned i,itemType q) ∨ e = (itemType q,returned i) := by
            simpa [transferEdges,hc,ok] using eq
          exact Or.inr ⟨i,r,n,a,ok.1,recursive_scan_has_exact_written_origin.mp hr,rfl,ok.2,which⟩
        · simp [transferEdges,hc,ok] at eq
  · rintro (⟨i,r,hr,rfl⟩ | ⟨i,r,n,a,lt,hr,hc,hn,which⟩)
    · exact Or.inl ⟨(i,r),recursive_scan_has_exact_written_origin.mpr hr,rfl⟩
    · exact Or.inr ⟨(i,r),recursive_scan_has_exact_written_origin.mpr hr,by
        simpa [transferEdges,hc,lt,hn] using which⟩

theorem ordinary_edges_include_rhs_to_return_and_not_its_reverse
    {p : LexicalTransfer} {q : Nat} {s : Located Stmt} {c : Call} {i : Nat} {r : RecBinder}
    (h : OriginRec p.file i r) :
    (rhsType i,returned i) ∈ (makePrefix p q s c).edges ∧
    (returned i,rhsType i) ∉ (makePrefix p q s c).edges := by
  rw [ordinary_edges_match_written_one_way_recursion_and_item_aliases,
    ordinary_edges_match_written_one_way_recursion_and_item_aliases]
  refine ⟨Or.inl ⟨i,r,h,rfl⟩,?_⟩
  intro bad
  rcases bad with ⟨j,_,_,eq⟩ | ⟨j,_,_,_,_,_,_,_,eq | eq⟩
  all_goals
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [returned,rhsType,itemType] at a b
    omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
