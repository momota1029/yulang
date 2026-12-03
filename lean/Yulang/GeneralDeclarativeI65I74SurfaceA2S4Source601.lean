import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Goal601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Names600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located RecBinder)
open S1 S1.File596

theorem authoredRecAt_iff_written_origin {f : File} {i : Nat} {r : RecBinder} :
    I116.authoredRecAt f i = some r ↔ OriginRec f i r := by
  constructor
  · intro h
    cases loc : f.rows[i]? with
    | none => simp [I116.authoredRecAt,loc] at h
    | some row =>
      cases tag : row.value with
      | recursive d =>
        have hit : recOf row.span d = r := by simpa [I116.authoredRecAt,loc,tag] using h
        exact ⟨row,d,loc,tag,hit.symm⟩
      | enum | role | impl | call => simp [I116.authoredRecAt,loc,tag] at h
  · rintro ⟨row,d,loc,tag,rfl⟩
    simp [I116.authoredRecAt,loc,tag]

theorem recRoster_iff_written_origin {f : File} {i : Nat} {r : RecBinder} :
    (i,r) ∈ recRoster f ↔ OriginRec f i r := by
  constructor
  · intro mem
    obtain ⟨j,_,look⟩ := List.mem_filterMap.mp mem
    obtain ⟨r',h,h'⟩ := Option.map_eq_some_iff.mp look
    have e : j = i ∧ r' = r := Prod.mk.inj h'
    rw [e.1,e.2] at h
    exact authoredRecAt_iff_written_origin.mp h
  · intro h
    have keep := authoredRecAt_iff_written_origin.mpr h
    obtain ⟨row,_,loc,_,_⟩ := h
    refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp loc).1,?_⟩
    rw [keep]
    rfl

private theorem filterMap_unique_position {α β : Type} (g : α → Option β)
    {l : List α} (unique : (l.filterMap g).Nodup)
    {i j : Nat} {a b : α} {v : β}
    (ha : l[i]? = some a) (hb : l[j]? = some b) (ga : g a = some v) (gb : g b = some v) :
    i = j := by
  induction l generalizing i j with
  | nil => simp at ha
  | cons lead xs ih =>
    cases i with
    | zero =>
      have equal : lead = a := Option.some.inj ha
      subst lead
      cases j with
      | zero => rfl
      | succ j =>
        have unseen : v ∉ xs.filterMap g := by
          have ud : (v::xs.filterMap g).Nodup := by simpa [ga] using unique
          exact (List.nodup_cons.mp ud).1
        exact False.elim (unseen (List.mem_filterMap.mpr ⟨b,List.mem_iff_getElem?.mpr ⟨j,hb⟩,gb⟩))
    | succ i =>
      cases j with
      | zero =>
        have equal : lead = b := Option.some.inj hb
        subst lead
        have unseen : v ∉ xs.filterMap g := by
          have ud : (v::xs.filterMap g).Nodup := by simpa [gb] using unique
          exact (List.nodup_cons.mp ud).1
        exact False.elim (unseen (List.mem_filterMap.mpr ⟨a,List.mem_iff_getElem?.mpr ⟨i,ha⟩,ga⟩))
      | succ j =>
        have tail : (xs.filterMap g).Nodup := by
          cases h : g lead with
          | none => simpa [h] using unique
          | some t =>
            have ud : (t::xs.filterMap g).Nodup := by simpa [h] using unique
            exact (List.nodup_cons.mp ud).2
        exact congrArg Nat.succ (ih tail ha hb)

private def enumKey (x : Located Stmt) : Option String :=
  match x.value with | .enum n _ => some n | _ => none

private def valueKey (x : Located Stmt) : Option String :=
  match x.value with
  | .recursive r => some r.name
  | .call c => some c.binding
  | _ => none

private theorem unique_names_at_source {f : File} (sc : SyntaxScope f) :
    (f.rows.filterMap enumKey).Nodup ∧ (f.rows.filterMap valueKey).Nodup := by
  unfold SyntaxScope scopeCheck grammarCheck at sc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at sc
  exact ⟨sc.2.1.1,sc.2.1.2.2⟩

theorem written_enum_name_has_only_one_position {f : File} {i j : Nat}
    {n t u : String} (scope : SyntaxScope f)
    (a : atStmt f i = some (.enum n t)) (b : atStmt f j = some (.enum n u)) : i = j := by
  obtain ⟨ra,ga,ta⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨rb,gb,tb⟩ := Option.map_eq_some_iff.mp b
  exact filterMap_unique_position enumKey (unique_names_at_source scope).1 (v := n) ga gb
    (by simp [enumKey,ta]) (by simp [enumKey,tb])

theorem written_recursive_name_has_only_one_position {f : File} {i j : Nat}
    {r s : RecBinder} (scope : SyntaxScope f)
    (a : OriginRec f i r) (b : OriginRec f j s) (same : r.name = s.name) :
    i = j := by
  obtain ⟨ra,da,ga,ta,rfl⟩ := a
  obtain ⟨rb,db,gb,tb,rfl⟩ := b
  change da.name = db.name at same
  exact filterMap_unique_position valueKey (unique_names_at_source scope).2 (v := da.name) ga gb
    (by simp [valueKey,ta]) (by simp [valueKey,tb,same])

theorem rec_at_position_has_a_unique_binder {f : File} {i : Nat}
    {r s : RecBinder} (a : OriginRec f i r) (b : OriginRec f i s) : r = s :=
  Option.some.inj ((authoredRecAt_iff_written_origin.mpr a).symm.trans
    (authoredRecAt_iff_written_origin.mpr b))

theorem readItem_named_sound {f : File} {q : Nat} {n t : String}
    {x : ItemOrigin} (hit : readItem f q (.variant n t) = some x) :
    ∃ i, x = .named i n t ∧ atStmt f i = some (.enum n t) := by
  obtain ⟨i,found,out⟩ := Option.map_eq_some_iff.mp hit
  have tag := List.find?_some found
  exact ⟨i,out.symm,beq_iff_eq.mp tag⟩

theorem readItem_rec_sound {f : File} {q a : Nat} {n : String}
    {x : ItemOrigin} (hit : readItem f q (.recCall n a) = some x) :
    ∃ i r, x = .recursive i r ∧ OriginRec f i r ∧ i < q ∧ r.name = n := by
  obtain ⟨⟨i,r⟩,found,out⟩ := Option.map_eq_some_iff.mp hit
  have mem := List.mem_of_find?_eq_some found
  have tag := List.find?_some found
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at tag
  exact ⟨i,r,out.symm,recRoster_iff_written_origin.mp mem,tag.1,tag.2⟩

private theorem can_read_named_item {f : File} {q : Nat} {n t : String}
    (scope : hasEnum f n t = true) :
    ∃ x, readItem f q (.variant n t) = some x := by
  obtain ⟨row,mem,tag⟩ := List.any_eq_true.mp scope
  obtain ⟨i,whereAt⟩ := List.mem_iff_getElem?.mp mem
  have look : atStmt f i = some (.enum n t) := by
    simp [atStmt,whereAt,beq_iff_eq.mp tag]
  have iIn : i ∈ I116.positions f := List.mem_range.mpr (List.getElem?_eq_some_iff.mp whereAt).1
  have someFind : ((I116.positions f).find? fun j => atStmt f j == some (.enum n t)).isSome = true :=
    List.find?_isSome.mpr ⟨i,iIn,by simp [look]⟩
  unfold readItem
  cases found : (I116.positions f).find? (fun j => atStmt f j == some (.enum n t)) with
  | none => simp [found] at someFind
  | some j => exact ⟨.named j n t,congrArg (Option.map (fun i => ItemOrigin.named i n t)) found⟩

private theorem can_read_recursive_item {f : File} {q a : Nat} {n : String}
    (scope : earlierRec f q n = true) :
    ∃ x, readItem f q (.recCall n a) = some x := by
  obtain ⟨row,mem,tag⟩ := List.any_eq_true.mp scope
  obtain ⟨i,whereAt⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp whereAt).1
  have earlier : i < q := by
    have le : (f.rows.take q).length ≤ q := by rw [List.length_take]; exact Nat.min_le_left _ _
    omega
  have raw : f.rows[i]? = some row := by
    simpa [List.getElem?_take,earlier] using whereAt
  cases ht : row.value with
  | recursive d =>
    let r := recOf row.span d
    have origin : OriginRec f i r := ⟨row,d,raw,ht,rfl⟩
    have rn : r.name = n := by simpa [r,recOf,ht] using tag
    have someFind : ((recRoster f).find? fun ir => ir.1 < q && ir.2.name == n).isSome = true :=
      List.find?_isSome.mpr ⟨(i,r),recRoster_iff_written_origin.mpr origin,by simp [earlier,rn]⟩
    unfold readItem
    cases h : (recRoster f).find? (fun ir => ir.1 < q && ir.2.name == n) with
    | none => simp [h] at someFind
    | some ir => exact ⟨.recursive ir.1 ir.2,congrArg (Option.map (fun ir => ItemOrigin.recursive ir.1 ir.2)) h⟩
  | enum | role | impl | call => simp [ht] at tag

theorem actual_call_supplies_its_item_without_selection {f : File} {q : Nat}
    {c : Call} (scope : SyntaxScope f) (call : CallAt f q c) :
    ∃ x, readItem f q c.operand = some x ∧ ExactItemRead f q c x := by
  obtain ⟨row,whereAt,isCall⟩ := Option.map_eq_some_iff.mp call
  have ws := S3.written_statement_is_scoped scope whereAt
  rw [isCall] at ws
  simp only [scopedStmt, Bool.and_eq_true] at ws
  cases operand : c.operand with
  | variant n t =>
    have h : hasEnum f n t = true := by simpa only [operand] using ws.2
    obtain ⟨x,get⟩ := can_read_named_item (q := q) h
    obtain ⟨i,rfl,look⟩ := readItem_named_sound get
    exact ⟨_,get,operand,look⟩
  | recCall n a =>
    have h : earlierRec f q n = true := by simpa only [operand] using ws.2
    obtain ⟨x,get⟩ := can_read_recursive_item (a := a) h
    obtain ⟨i,r,rfl,loc,prior,rn⟩ := readItem_rec_sound get
    exact ⟨_,get,loc,prior,a,by rw [rn,operand]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
