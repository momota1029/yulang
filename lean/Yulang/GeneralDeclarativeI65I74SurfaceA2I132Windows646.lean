import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Goal646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

theorem role_decl_splice646 {f : Source2} {i : Nat} {row : Row2}
    (atRow : f.rows[i]? = some row) :
    ∃ b a, f.emit = b ++ row.emit ++ a ∧ b.utf8ByteSize = f.rowAt i := by
  let blocks := f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]
  have bound : i < f.rows.length := (List.getElem?_eq_some_iff.mp atRow).1
  have bmap : i < (f.rows.map Row2.emit).length := by simpa using bound
  have href : blocks[i]? = some row.emit := by
    rw [List.getElem?_append_left bmap,List.getElem?_map,atRow,Option.map_some]
  obtain ⟨b,a,join,sz⟩ := intercalate_row_splice645 "\n\n" blocks i _ href
  refine ⟨b,a ++ "\n",?_,?_⟩
  · change String.intercalate "\n\n" blocks ++ "\n" = _
    rw [join]
    simp only [String.append_assoc]
  · rw [sz]
    dsimp only [blocks]
    rw [List.take_append_of_le_length (Nat.le_of_lt bmap), ← List.map_take, List.map_map]
    rfl

theorem role_token_from_decl646 {f : Source2}
    {i : Nat} {row : Row2} (atRow : f.rows[i]? = some row)
    (ls : List String) (front token rest : String) (tail : List String)
    (rowText : row.emit = String.intercalate "\n" (ls ++ (front ++ token ++ rest)::tail))
    (pos : 0 < token.utf8ByteSize) (flag : Bool) :
    OriginalTokenBytes645 f.emit.toUTF8 (roleToken646 f i ls front token flag) := by
  obtain ⟨before,after,out,asz⟩ := role_decl_splice646 atRow
  have atLine : (ls ++ (front ++ token ++ rest)::tail)[ls.length]? =
      some (front ++ token ++ rest) := by simp
  obtain ⟨lb,la,inn,isz⟩ := intercalate_row_splice645 "\n" _ _ _ atLine
  have isize : lb.utf8ByteSize = I122.linesBytes ls := by
    rw [isz,List.take_append_of_le_length (Nat.le_refl ls.length)]
    simp [I122.linesBytes,show "\n".utf8ByteSize = 1 by decide]
  have whole : f.emit = (before ++ lb ++ front) ++ token ++ (rest ++ la ++ after) := by
    rw [out,rowText,inn]
    simp only [String.append_assoc]
  have hh := written_slice_from_splice645 whole pos
  have sz : (before ++ lb ++ front).utf8ByteSize =
      f.rowAt i + I122.linesBytes ls + front.utf8ByteSize := by
    simp [String.utf8ByteSize_append,asz,isize]
  dsimp only at hh
  rw [sz] at hh
  exact hh


theorem role_child_impl_written646 {f : Source2} {seed : String} {w : Scope}
    {v : LeafOrigin} (h : LeafWritten f.shadow seed w v) :
    f.rows[v.row]? = some (.legacy (.impl v.impl)) := by
  have sh := h.2.2.1
  obtain ⟨s,⟨_,d,hd,_,hit⟩,ok,own⟩ := h.2.1.1
  rw [own,sh] at hd
  have id : d = v.impl := (Decl629.impl.inj (Option.some.inj hd)).symm
  have nm : v.impl.head = .named seed := id ▸ hit.mp ok
  cases atRow : f.rows[v.row]? with
  | none => simp [Source2.shadow,List.getElem?_map,atRow] at sh
  | some row =>
    cases row with
    | legacy d =>
      have eq : d = .impl v.impl := by
        simpa [Source2.shadow,List.getElem?_map,atRow] using sh
      exact congrArg (fun x => some (Row2.legacy x)) eq
    | role d => simp [Source2.shadow,List.getElem?_map,atRow] at sh
    | impl d =>
      simp only [Source2.shadow,List.getElem?_map,atRow,Option.map_some,
        Option.some.injEq,Decl629.impl.injEq] at sh
      simp [← sh] at nm

theorem role_child_holder_written646 {f : Source2} {seed : String} {w : Scope}
    {v : LeafOrigin} (part : MultiHeaderPartition f) (h : LeafWritten f.shadow seed w v) :
    f.rows[v.holder]? = some (.legacy (.role v.role)) := by
  have impl := role_child_impl_written646 h
  have role := h.2.2.2.1.1
  have name := legacy_leaf_names_declaring_role645 h
  cases e : f.rows[v.holder]? with
  | none => simp [Source2.shadow,List.getElem?_map,e] at role
  | some row =>
    cases row with
    | legacy d =>
      have hd : d = .role v.role := by
        simpa [Source2.shadow,List.getElem?_map,e] using role
      exact congrArg (fun x => some (Row2.legacy x)) hd
    | role d =>
      have hd : d.declaration = v.role := by
        simpa [Source2.shadow,List.getElem?_map,e] using role
      exact False.elim (part.2 v.row v.impl impl v.holder d e (hd ▸ name.symm))
    | impl d => simp [Source2.shadow,List.getElem?_map,e] at role

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
