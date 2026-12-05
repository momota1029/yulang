import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Windows645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

private theorem authored_enum_nonempty645 (f : Source2) (name tag : String) (j : Nat)
    (lex : f.rows.all Row2.lex = true) (hn : EnumWritten f.shadow name tag j) :
    0 < name.utf8ByteSize := by
  have he := hn.1
  cases e : f.rows[j]? with
  | none => simp [Source2.shadow,List.getElem?_map,e] at he
  | some row =>
    cases row with
    | role r => simp [Source2.shadow,List.getElem?_map,e] at he
    | impl v => simp [Source2.shadow,List.getElem?_map,e] at he
    | legacy v =>
      have eq : v = .enum name tag := by simpa [Source2.shadow,List.getElem?_map,e] using he
      subst v
      have vl := List.all_eq_true.mp lex _ (source_row_occurs633 e)
      have ids : identifier name = true ∧ identifier tag = true := by
        simpa [Row2.lex,declLex,names] using vl
      have nz : name.utf8ByteSize ≠ 0 := by
        intro eq
        have n : name = "" := String.utf8ByteSize_eq_zero_iff.mp eq
        subst name
        exact Bool.false_ne_true ids.1
      exact Nat.pos_of_ne_zero nz

private theorem body_token_nonempty645 (t : String) : 0 < (Body.string t).emit.utf8ByteSize := by
  have h : "\"".utf8ByteSize = 1 := by decide
  simp [Body.emit,String.utf8ByteSize_append,h]

/-- The original-position adapter is complete for the authored leaf,
including a declaring role that follows binary rows. -/
theorem original_leaf_type645 {d : UpperDoc} {f : Source2} {seed : String} {scope : Scope}
    {v : LeafOrigin} {g : GroundChild} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    (pref : v.row < UpperDoc.legacyLength f)
    (src : LeafWritten f.shadow seed scope v)
    (payload : ExactChild f.shadow seed scope v g) :
    ∃ o, readOriginalType645 d f g = some o ∧ LeafTypeWritten645 d.emit.toUTF8 d f v o := by
  obtain ⟨seat,holder,_,slot,ty,_⟩ := payload
  have hi := producer_impl_is_original645 f v.row v.impl pref src.2.2.1
  have hr := producer_leaf_role_is_original645 can.2.2.2.2.2.2 pref src
  have nm := legacy_leaf_names_declaring_role645 src
  have t := src.2.2.2.2.2.2.1
  obtain ⟨⟨k,df,member,_,choice⟩,nom⟩ := t
  have pos := authored_enum_nonempty645 f _ _ _ can.2.2.1 nom
  rcases choice with ⟨written,origin⟩ | ⟨omitted,rhs,origin⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit
    let prefText := I122.assocPrefix v.slot
    let o := originalToken645 d f v.row ls prefText v.ty.nominal false
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ ((prefText ++ v.ty.nominal ++ "") ::
          v.impl.body.toList.map bodyLine)) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,outLine,Rhs629.emit,Rhs.emit]
    have window := original_token_from_decl645 l can hi ls prefText v.ty.nominal "" _
      layout pos false
    refine ⟨o,?_,window,Or.inl ⟨written,hi,rfl⟩⟩
    simp [readOriginalType645,seat,slot,ty,hi,origin,written,o,ls,prefText]
  · let ls := [v.role.header] ++ (v.role.types.take k).map typeLine
    let prefText := I122.assocPrefix v.slot
    let o := originalToken645 d f v.holder ls prefText v.ty.nominal true
    have mem : v.role.types[k]? = some (v.slot,some v.ty.nominal) := rhs ▸ member.1
    have decomp : v.role.types =
        v.role.types.take k ++ (v.slot,some v.ty.nominal)::v.role.types.drop (k+1) := by
      have split := List.take_append_drop (k+1) v.role.types
      rw [List.take_add_one,mem] at split
      simpa [List.append_assoc] using split.symm
    have mapt : v.role.types.map typeLine =
        (v.role.types.take k).map typeLine ++ typeLine (v.slot,some v.ty.nominal)::
          (v.role.types.drop (k+1)).map typeLine := by
      simpa only [List.map_append,List.map_cons] using congrArg (List.map typeLine) decomp
    have layout : (Row2.legacy (.role v.role)).emit =
        String.intercalate "\n" (ls ++ ((prefText ++ v.ty.nominal ++ "") ::
          ((v.role.types.drop (k+1)).map typeLine ++ [v.role.signature] ++
            v.role.defaultBody.toList.map bodyLine))) := by
      simp only [Row2.emit,Decl629.emit,Role629.lines]
      rw [mapt]
      simp only [ls,prefText,typeLine,I122.assocPrefix,Option.elim_some,
        List.append_assoc,List.cons_append,String.append_assoc,String.append_empty]
    have window := original_token_from_decl645 l can hr ls prefText v.ty.nominal "" _
      layout pos true
    have got := (member_lookup_iff v.role v.slot k df).mpr member
    rw [rhs] at got
    refine ⟨o,?_,window,Or.inr ⟨omitted,hr,k,mem,rfl⟩⟩
    simp [readOriginalType645,seat,holder,slot,ty,hi,hr,origin,omitted,got,nm,o,ls,prefText]

theorem original_leaf_body645 {d : UpperDoc} {f : Source2} {seed : String} {scope : Scope}
    {v : LeafOrigin} {g : GroundChild} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    (pref : v.row < UpperDoc.legacyLength f)
    (src : LeafWritten f.shadow seed scope v)
    (payload : ExactChild f.shadow seed scope v g) :
    ∃ o, readOriginalBody645 d f g = some o ∧ LeafBodyWritten645 d.emit.toUTF8 d f v o := by
  obtain ⟨seat,holder,_,_,_,body⟩ := payload
  have hi := producer_impl_is_original645 f v.row v.impl pref src.2.2.1
  have hr := producer_leaf_role_is_original645 can.2.2.2.2.2.2 pref src
  have nm := legacy_leaf_names_declaring_role645 src
  have choice := src.2.2.2.2.2.2.2.2.2
  let token := (Body.string v.body.text).emit
  have pos : 0 < token.utf8ByteSize := body_token_nonempty645 _
  rcases choice with ⟨written,origin⟩ | ⟨omitted,deflt,origin⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit ++ v.impl.outputs.map outLine
    let prefText := bodyPrefix v.role.method
    let o := originalToken645 d f v.row ls prefText token false
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,bodyLine,token]
    have window := original_token_from_decl645 l can hi ls prefText token "" [] layout pos false
    refine ⟨o,?_,window,Or.inl ⟨written,hi,rfl⟩⟩
    simp [readOriginalBody645,seat,holder,body,hi,hr,origin,written,nm,o,ls,prefText,token]
  · let ls := [v.role.header] ++ v.role.types.map typeLine ++ [v.role.signature]
    let prefText := bodyPrefix v.role.method
    let o := originalToken645 d f v.holder ls prefText token true
    have layout : (Row2.legacy (.role v.role)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Role629.lines,ls,prefText,deflt,bodyLine,token]
    have window := original_token_from_decl645 l can hr ls prefText token "" [] layout pos true
    refine ⟨o,?_,window,Or.inr ⟨omitted,hr,deflt,rfl⟩⟩
    simp [readOriginalBody645,seat,holder,body,hi,hr,origin,omitted,deflt,nm,o,ls,prefText,token]

theorem original_leaf_written645 {d : UpperDoc} {f : Source2} {seed : String} {scope : Scope}
    {v : LeafOrigin} {g : GroundChild} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    (pref : v.row < UpperDoc.legacyLength f)
    (src : LeafWritten f.shadow seed scope v)
    (payload : ExactChild f.shadow seed scope v g) :
    ∃ o, readOriginalLeaf645 d.emit.toUTF8 d f g = some o ∧
      LeafTypeWritten645 d.emit.toUTF8 d f v o.ty ∧
      LeafBodyWritten645 d.emit.toUTF8 d f v o.body := by
  obtain ⟨t,rt,tt⟩ := original_leaf_type645 l can pref src payload
  obtain ⟨b,rb,bt⟩ := original_leaf_body645 l can pref src payload
  have tc := (token_bytes_exact645 _ _).mpr tt.1
  have bc := (token_bytes_exact645 _ _).mpr bt.1
  exact ⟨⟨t,b⟩,by simp only [readOriginalLeaf645,rt,rb,Option.bind_eq_bind,Option.bind_some,tc,bc,Bool.and_self,ite_true],tt,bt⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
