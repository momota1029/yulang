import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotRegistry581

/-! The two source locations in an enum read contain literal UTF-8
bytes of the same name and tag. The authority is neither a raw row
with the right shape nor equality of numeric constructor codes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

theorem scoped_enum_type_has_the_original_declaration_bytes
    {f : File} {q : Nat} {c : Call} {t : Tape} {i : Nat} {n tag : String}
    (sc : SyntaxScope f) (tape : ExactTape f q c t)
    (written : WrittenTypeClass f (key i) (.writtenNullaryEnum i n tag)) :
    ∃ row, t.top[i]? = some row ∧ row.header = .enumDecl n tag ∧
      row.raw.bytes = ("enum " ++ n ++ " = " ++ tag).toUTF8.data.toList ∧ n ≠ "list" := by
  obtain ⟨n',tag',source,cls⟩ := written_type_class_at_source_iff.mp written
  cases cls
  unfold EnumAt atStmt at source
  cases loc : f.statements[i]? with
  | none => simp [loc] at source
  | some stmt =>
    have value : stmt.value = .enum n tag := by simpa [loc] using source
    obtain ⟨_,h⟩ := Source576.located_row_scope sc loc
    rw [SourceSpelling,value] at h
    simp only [Bool.and_eq_true_iff] at h
    have inTape : i < t.top.length := by
      rw [tape.topCount]
      exact (List.getElem?_eq_some_iff.mp loc).choose
    let row := t.top[i]
    have hrow : t.top[i]? = some row := List.getElem?_eq_some_iff.mpr ⟨inTape,rfl⟩
    obtain ⟨actual,actualAt,_,head,bytes⟩ := (tape.topExact i row).mp hrow
    have eq : actual = stmt := Option.some.inj (actualAt.symm.trans loc)
    subst actual
    refine ⟨row,hrow,by simpa [value,headerOf] using head,bytes.trans ?_,?_⟩
    · exact congrArg Array.toList (beq_iff_eq.mp h.2)
    · intro eq
      rw [eq] at h
      exact Bool.false_ne_true h.1.1

theorem written_variant_operand_has_the_original_bytes
    {f : File} {q : Nat} {c : Call} {n tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (item : c.item.value = .variant n tag) :
    sourceSlice f c.item.span = (n ++ "::" ++ tag).toUTF8.data.toList := by
  unfold CallAt atStmt at ca
  cases loc : f.statements[q]? with
  | none => simp [loc] at ca
  | some stmt =>
    have value : stmt.value = .invocation c := by simpa [loc] using ca
    obtain ⟨⟨span,_⟩,h⟩ := Source576.located_row_scope sc loc
    rw [SourceSpelling,value] at h
    dsimp only at h
    rw [item] at h
    simp only [Bool.and_eq_true_iff,atOffset,beq_iff_eq] at h
    let pro := ("my " ++ c.binding ++ " = ") ++ "["
    let text := n ++ "::" ++ tag
    let ender := "]." ++ c.method ++ " ()"
    have full : TextAt f stmt.span (pro ++ text ++ ender) = true := by
      simpa only [pro,text,ender,String.append_assoc,operandText] using h.1.1.2
    have begin : c.item.span.startByte = stmt.span.startByte + pro.utf8ByteSize := by
      rw [h.2.1,h.1.2.1]
      simp only [pro,String.utf8ByteSize_append,Nat.add_assoc]
    have finish : c.item.span.endByte = stmt.span.startByte + pro.utf8ByteSize + text.utf8ByteSize := by
      rw [h.2.2,begin]
      rfl
    unfold sourceSlice
    rw [begin,finish]
    have bounds := of_decide_eq_true span
    exact Source576.written_utf8_window_reads_the_middle_token f.text pro text ender
      stmt.span.startByte stmt.span.endByte (Nat.le_of_lt bounds.2.1) bounds.2.2 full

theorem an_actual_enum_read_has_both_independent_original_spellings
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : EnumRead}
    (sc : SyntaxScope f) (ca : CallAt f q c) (tape : ExactTape f q c t)
    (typed : ExactPrefix f q c t p) (readback : readEnumOperand p = some r) :
    ∃ n tag row,
      c.item.value = .variant n tag ∧
      t.top[r.enumSource]? = some row ∧ row.header = .enumDecl n tag ∧
      row.raw.bytes = ("enum " ++ n ++ " = " ++ tag).toUTF8.data.toList ∧
      sourceSlice f c.item.span = (n ++ "::" ++ tag).toUTF8.data.toList ∧ n ≠ "list" := by
  obtain ⟨⟨n,tag,origin⟩,_,_,_,_⟩ := enum_receipt_replays readback
  have written := typed.exactOccurrence.itemOrigin
  rw [origin] at written
  cases item : c.item.value with
  | recCall name arg => simp [WrittenItem,item] at written
  | variant n' tag' =>
    have info : n' = n ∧ tag' = tag ∧ EnumAt f r.enumSource n' tag' ∧
        SourceItem f c.item.value (.inl r.enumSource) := by simpa [WrittenItem,item] using written
    obtain ⟨row,exactRow,head,bytes,notList⟩ := scoped_enum_type_has_the_original_declaration_bytes
      sc tape (.enum info.2.2.1)
    exact ⟨n',tag',row,rfl,exactRow,head,bytes,written_variant_operand_has_the_original_bytes
      sc ca item,notList⟩

/-- A positive registry entry in the named arm points to the same
absolute owner and bytes in the tape. This does not assert that its
type matches the typed item or that the candidate is elected. -/
theorem actual_named_candidate_points_to_the_original_enum_tape_row
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {s : Stage}
    {ord src : Nat} {d : Impl} {name : String}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (exact : ExactStage f q c p s)
    (written : LookupImpl f ord src d) (named : d.head = .named name) :
    ∃ r owner tag tapeRow,
      s.registry[ord]? = some r ∧ r.source = src ∧
      r.declaration.head = [.app (key owner) []] ∧
      (⟨src,.rigidHead,owner⟩ : Link) ∈ t.links ∧
      t.top[owner]? = some tapeRow ∧ tapeRow.header = .enumDecl name tag ∧
      tapeRow.raw.bytes = ("enum " ++ name ++ " = " ++ tag).toUTF8.data.toList := by
  obtain ⟨r,pat,row,rsrc,head,kind⟩ :=
    every_original_impl_ordinal_has_a_correctly_typed_written_head exact written
  rw [named] at kind
  obtain ⟨owner,tag,cls,rfl⟩ :
      ∃ owner tag, WrittenTypeClass f (key owner) (.writtenNullaryEnum owner name tag) ∧
        pat = .app (key owner) [] := kind
  obtain ⟨rowS,orig,expr⟩ := Emit574.registry_entry_source written
  have impl : ImplAt f src d := by simp [ImplAt,atStmt,orig,expr]
  obtain ⟨name',tag',atType,eq⟩ := written_type_class_at_source_iff.mp cls
  cases eq
  have inTape : (⟨src,.rigidHead,owner⟩ : Link) ∈ t.links :=
    (tape.allLinks _).mpr ⟨d,name,impl,named,⟨tag,atType⟩⟩
  obtain ⟨b,bAt,bHeader,bBytes,_⟩ :=
    scoped_enum_type_has_the_original_declaration_bytes sc tape cls
  exact ⟨r,owner,tag,b,row,rsrc,head,inTape,bAt,bHeader,bBytes⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
