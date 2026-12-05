import Yulang.GeneralDeclarativeI65I74SurfaceA2I131CanonicalBlocks649
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131UseFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

def textPrefix649 (ls : List String) : Nat :=
  (ls.map (fun s => s.utf8ByteSize+2)).sum

theorem packed_text_prefix649 (ls : List PackedBlock) :
    packBytePrefix648 ls = textPrefix649 (ls.map PackedBlock.text) := by
  induction ls with
  | nil => rfl
  | cons a as ih => simpa [packBytePrefix648,textPrefix649] using congrArg (a.text.utf8ByteSize+2+·) ih

/-- A literal block decomposition supplies a physical window in the
actual projection, regardless of which file originally supplied it. -/
theorem window_from_text_partition649 {p : PackedEntry} {before after : List String} {b : String}
    (frame : p.blocks.map PackedBlock.text = before ++ b :: after)
    {pre tok post : String} (layout : b = pre ++ tok ++ post) (pos : 0 < tok.utf8ByteSize) :
    AtProjectedBlock p (I122.slice (textPrefix649 before+pre.utf8ByteSize) tok) := by
  obtain ⟨bs,tail,shape,preEq,postEq⟩ := List.map_eq_append_iff.mp frame
  cases tail with
  | nil => contradiction
  | cons x xs =>
    have hb : x.text = b := (List.cons.inj (show x.text :: xs.map PackedBlock.text = b :: after from postEq)).1
    have here := token_inside_projected_block648 p bs xs x pre tok post shape (hb.trans layout) pos
    simpa only [packed_text_prefix649,preEq] using here

theorem join_last_size649 (ls : List String) (s : String) :
    (String.intercalate "\n\n" (ls ++ [s])).utf8ByteSize = textPrefix649 ls+s.utf8ByteSize := by
  induction ls with
  | nil => simp [textPrefix649]
  | cons a as ih =>
    rw [List.cons_append,String.intercalate_cons_of_ne_nil (by simp)]
    simp [String.utf8ByteSize_append,show "\n\n".utf8ByteSize=2 from rfl,ih,textPrefix649,Nat.add_assoc]

theorem extra_prefix_size649 (u : UpperForm) :
    textPrefix649 (UpperExtraBlocks649 u) = u.extra.utf8ByteSize := by
  cases u <;> simp [UpperExtraBlocks649,UpperForm.extra,textPrefix649,String.utf8ByteSize_append,
    show "\n\n".utf8ByteSize = 2 from rfl]

theorem prelude_prefix_size649 {d : UpperDoc} {f : Source2} (lex : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    d.callSitePrefix.utf8ByteSize =
      textPrefix649 (UpperExtraBlocks649 d.form ++ f.rows.map Row2.emit ++ [f.recursion.emit]) +
        f.producer.emit.utf8ByteSize+1 := by
  have u := (authored_prelude_layout645 lex can).1
  unfold UpperDoc.callSitePrefix
  rw [u]
  unfold producerPrefix645
  rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit] =
    (f.rows.map Row2.emit ++ [f.recursion.emit]) ++ [f.producer.emit] by simp [List.append_assoc]]
  simp only [String.utf8ByteSize_append,join_last_size649,show "\n".utf8ByteSize=1 from rfl]
  have add (a b : List String) : textPrefix649 (a ++ b) =
      textPrefix649 a + textPrefix649 b := by simp [textPrefix649]
  rw [add,add,add,extra_prefix_size649]
  omega

private theorem identifier_positive649 (n : String) (h : identifier n = true) :
    0 < n.utf8ByteSize := by
  cases e : n.utf8ByteSize with
  | zero =>
    have q := String.utf8ByteSize_eq_zero_iff.mp e
    subst n
    contradiction
  | succ => omega

/-- Field member belongs to the call block, while a nominal companion
member belongs to the first companion block. -/
theorem upper_member_window649 {p : PackedEntry} {d : UpperDoc} {f : Source2}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f) (lex : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    AtProjectedBlock p d.memberSite := by
  cases form : d.form with
  | field lit =>
    let before := UpperExtraBlocks649 d.form ++ f.rows.map Row2.emit ++ [f.recursion.emit]
    let pre := f.producer.emit ++ "\n" ++ d.callPrefix ++ "{"
    let post := ": \\" ++ lit.binder ++ " -> " ++ (Body.string lit.body).emit ++ "}" ++
      d.callMiddle ++ d.ordinary.emit ++ ")"
    have eq : p.blocks.map PackedBlock.text = before ++
        (f.producer.emit ++ "\n" ++ d.callLine) :: [] := by
      simpa [UpperBlocks649,before,List.append_assoc] using frame
    have lf : lit.Lex := by simpa [form,UpperForm.Lex] using lex.2.2.2
    have text : f.producer.emit ++ "\n" ++ d.callLine = pre ++ lit.field ++ post := by
      simp [UpperDoc.callLine,UpperForm.receiver,FieldLit.emit,form,pre,post,String.append_assoc]
    have out := window_from_text_partition649 eq text (identifier_positive649 _ lf.1)
    have loc : d.memberSite = I122.slice (textPrefix649 before+pre.utf8ByteSize) lit.field := by
      simp only [UpperDoc.memberSite,UpperDoc.memberBefore,UpperForm.lookupName,form,pre,
        String.utf8ByteSize_append,prelude_prefix_size649 lex can,before,Nat.add_assoc]
      rfl
    exact loc ▸ out
  | companion c v =>
    have lexC : c.Lex ∧ v.Lex := by simpa [form,UpperForm.Lex] using lex.2.2.2
    have eq : p.blocks.map PackedBlock.text = [] ++ c.emit ::
        (f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine]) := by
      simpa [UpperBlocks649,UpperExtraBlocks649,form] using frame
    have layout : c.emit = (c.header ++ "\n" ++ c.methodPrefix) ++ c.method ++ c.memberSuffix := rfl
    have out := window_from_text_partition649 eq layout (identifier_positive649 _ lexC.1.2.2.2.2.1)
    simpa [UpperDoc.memberSite,UpperDoc.memberBefore,UpperForm.lookupName,form,textPrefix649] using out

/-- The nominal field involved in an upper collision is also a token
of the first companion block, not the value's field spelling. -/
theorem upper_collision_field_window649 {p : PackedEntry} {d : UpperDoc} {f : Source2}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f)
    {c : CompanionLit} {v : NomLit} (form : d.form = .companion c v) (lex : d.Lex) :
    AtProjectedBlock p (nominalFieldSite645 c) := by
  have hc : c.Lex ∧ v.Lex := by simpa [form,UpperForm.Lex] using lex.2.2.2
  have eq : p.blocks.map PackedBlock.text = [] ++ c.emit ::
      (f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine]) := by
    simpa [UpperBlocks649,UpperExtraBlocks649,form] using frame
  have text : c.emit = ("struct " ++ c.owner ++ " { ") ++ c.label ++
      (": " ++ c.inputEnum ++ " } with:" ++ "\n" ++ c.methodPrefix ++ c.method ++ c.memberSuffix) := by
    simp [CompanionLit.emit,CompanionLit.header,String.append_assoc]
  simpa [nominalFieldSite645,textPrefix649] using
    window_from_text_partition649 eq text (identifier_positive649 _ hc.1.2.1)

/-- The released binding read on the upper route is contained in the
actual final call block. -/
theorem upper_use_window649 {p : PackedEntry} {d : UpperDoc} {f : Source2}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f) (lex : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) {s : Site}
    (auth : UpperUseWritten d f s) :
    AtProjectedBlock p s := by
  let before := UpperExtraBlocks649 d.form ++ f.rows.map Row2.emit ++ [f.recursion.emit]
  let leader := f.producer.emit ++ "\n" ++ d.callPrefix ++ d.form.receiver ++ d.callMiddle
  have eq : p.blocks.map PackedBlock.text = before ++
      (f.producer.emit ++ "\n" ++ d.callLine) :: [] := by
    simpa [UpperBlocks649,before,List.append_assoc] using frame
  have prefixEq : d.argumentSite.lo = textPrefix649 before + leader.utf8ByteSize := by
    simp [UpperDoc.argumentSite,I122.slice,prelude_prefix_size649 lex can,leader,before,Nat.add_assoc,show "\n".utf8ByteSize=1 from rfl]
  have useWindow (front callee a suffix : String)
      (hw : d.ordinary.emit = front ++ callee ++ " " ++ a ++ suffix)
      (ha : identifier a = true)
      (where_ : s = I122.slice (d.argumentSite.lo+(front++callee++" ").utf8ByteSize) a) :
      AtProjectedBlock p s := by
    have txt : f.producer.emit ++ "\n" ++ d.callLine =
        (leader ++ front ++ callee ++ " ") ++ a ++ (suffix ++ ")") := by
      simp [UpperDoc.callLine,hw,leader,String.append_assoc]
    rw [where_,prefixEq]
    have r := window_from_text_partition649 eq txt (identifier_positive649 _ ha)
    simpa [String.utf8ByteSize_append,Nat.add_assoc] using r
  cases arg : d.ordinary with
  | atom n tag => simp [UpperUseWritten,arg] at auth
  | direct c a =>
    have h := lex.2.2.1
    rw [arg] at h
    have nm : (identifier c && identifier a) = true := by simpa [WrittenArg.lex,names] using h
    simp only [UpperUseWritten,arg] at auth
    exact useWindow "" c a "" (by simp [arg,WrittenArg.emit]) (show identifier c = true ∧ identifier a = true from by simpa only [Bool.and_eq_true] using nm).2 auth.2
  | listed c a =>
    have h := lex.2.2.1
    rw [arg] at h
    have nm : (identifier c && identifier a) = true := by simpa [WrittenArg.lex,names] using h
    simp only [UpperUseWritten,arg] at auth
    exact useWindow "[" c a "]" (by simp [arg,WrittenArg.emit]) (show identifier c = true ∧ identifier a = true from by simpa only [Bool.and_eq_true] using nm).2 auth.2
  | record l c a =>
    have h := lex.2.2.1
    rw [arg] at h
    have nm : identifier l = true ∧ identifier c = true ∧ identifier a = true := by
      simpa [WrittenArg.lex,names,and_assoc] using h
    simp only [UpperUseWritten,arg] at auth
    exact useWindow ("{"++l++": ") c a "}" (by simp [arg,WrittenArg.emit,String.append_assoc]) nm.2.2 auth.2

/-- Transport a lexical row token through optional companion blocks and
the exact prelude partition. No equality of local row indices is assumed. -/
theorem upper_token_inside_partition649 {p : PackedEntry} {d : UpperDoc} {f : Source2}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f)
    {i : Nat} {row : Row2} (atRow : f.rows[i]? = some row)
    (ls : List String) (front token rest : String) (tail : List String)
    (layout : row.emit = String.intercalate "\n" (ls ++ (front ++ token ++ rest)::tail))
    (pos : 0 < token.utf8ByteSize) (flag : Bool) :
    AtProjectedBlock p (originalToken645 d f i ls front token flag).site := by
  let pre := UpperExtraBlocks649 d.form ++ (f.rows.take i).map Row2.emit
  let post := (f.rows.drop (i+1)).map Row2.emit ++
    [f.recursion.emit, f.producer.emit ++ "\n" ++ d.callLine]
  have hi := (List.getElem?_eq_some_iff.mp atRow).1
  have split : f.rows = f.rows.take i ++ row :: f.rows.drop (i+1) := by
    have eq := (List.getElem?_eq_some_iff.mp atRow).2
    rw [← eq, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have frames : p.blocks.map PackedBlock.text = pre ++ row.emit :: post := by
    unfold UpperBlocks649 at frame
    have maps := congrArg (List.map Row2.emit) split
    simpa [pre,post,List.map_append,List.append_assoc] using frame.trans
      (congrArg (fun xs => UpperExtraBlocks649 d.form ++ xs ++ _) maps)
  have sz : textPrefix649 pre = originalRow645 d f i := by
    have ap (xs ys : List String) : textPrefix649 (xs++ys) =
        textPrefix649 xs + textPrefix649 ys := by simp [textPrefix649]
    rw [show pre = _ from rfl,ap,extra_prefix_size649]
    simp [originalRow645,Source2.rowAt,textPrefix649,List.map_map,Function.comp_def]
  have atLine : (ls ++ (front ++ token ++ rest)::tail)[ls.length]? =
      some (front ++ token ++ rest) := by simp
  obtain ⟨lb,la,inner,isize⟩ := intercalate_row_splice645 "\n" _ _ _ atLine
  have linen : lb.utf8ByteSize = I122.linesBytes ls := by
    rw [isize,List.take_append_of_le_length (Nat.le_refl ls.length)]
    simp [I122.linesBytes,show "\n".utf8ByteSize = 1 from rfl]
  have shape : row.emit = (lb ++ front) ++ token ++ (rest ++ la) := by
    rw [layout,inner]
    simp only [String.append_assoc]
  have main := window_from_text_partition649 frames shape pos
  simpa [originalToken645,partSite,I122.slice,String.utf8ByteSize_append,sz,linen,Nat.add_assoc] using main

theorem upper_type_window_inside649 {p : PackedEntry} {d : UpperDoc} {f : Source2} {bytes : ByteArray}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f) {v : I123.LeafOrigin} {o : WrittenToken645}
    (h : LeafTypeWritten645 bytes d f v o) : AtProjectedBlock p o.site := by
  obtain ⟨original,same⟩ := h
  rcases same with ⟨written,hi,rfl⟩ | ⟨omitted,hr,k,mem,rfl⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit
    let prefText := I122.assocPrefix v.slot
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ ((prefText ++ v.ty.nominal ++ "") ::
          v.impl.body.toList.map bodyLine)) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,outLine,Rhs629.emit,Rhs.emit]
    have pos : 0 < v.ty.nominal.utf8ByteSize := by
      have h := original.1
      simp only [originalToken645,partSite,I122.slice] at h
      omega
    exact upper_token_inside_partition649 frame hi ls prefText v.ty.nominal "" _ layout pos false
  · let ls := [v.role.header] ++ (v.role.types.take k).map typeLine
    let prefText := I122.assocPrefix v.slot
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
    have pos : 0 < v.ty.nominal.utf8ByteSize := by
      have h := original.1
      simp only [originalToken645,partSite,I122.slice] at h
      omega
    exact upper_token_inside_partition649 frame hr ls prefText v.ty.nominal "" _ layout pos true

theorem upper_body_window_inside649 {p : PackedEntry} {d : UpperDoc} {f : Source2} {bytes : ByteArray}
    (frame : p.blocks.map PackedBlock.text = UpperBlocks649 d f) {v : I123.LeafOrigin} {o : WrittenToken645}
    (h : LeafBodyWritten645 bytes d f v o) : AtProjectedBlock p o.site := by
  let token := (Body.string v.body.text).emit
  have pos : 0 < token.utf8ByteSize := by
    have q : "\"".utf8ByteSize = 1 := rfl
    simp [token,Body.emit,String.utf8ByteSize_append,q]
  rcases h.2 with ⟨written,hi,rfl⟩ | ⟨omitted,hr,deflt,rfl⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit ++ v.impl.outputs.map outLine
    let prefText := bodyPrefix v.role.method
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,bodyLine,token]
    exact upper_token_inside_partition649 frame hi ls prefText token "" [] layout pos false
  · let ls := [v.role.header] ++ v.role.types.map typeLine ++ [v.role.signature]
    let prefText := bodyPrefix v.role.method
    have layout : (Row2.legacy (.role v.role)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Role629.lines,ls,prefText,deflt,bodyLine,token]
    exact upper_token_inside_partition649 frame hr ls prefText token "" [] layout pos true

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
