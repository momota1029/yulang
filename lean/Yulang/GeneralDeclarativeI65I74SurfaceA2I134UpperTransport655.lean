import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperWire655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

/-- Drop only the ordinary receiver metadata from an original role-row
argument. The actual call-site token may be reanchored independently. -/
def fromOrdinaryRow655 (a : ArgumentRead) (atSite : FileSite) : BoundRow655 :=
  ⟨a.nominal,a.declaredBinder,a.field,a.callback,a.body,atSite,a.declarationSite,
    a.fieldRowSite,a.constructorSite,a.callbackSite,a.operationDecl⟩

/-- A previously known row binding, read from the same original prelude,
round-trips into the receiver-independent row reader if the new front
supplies the same actual name with a checked original occurrence.
There is no type/row change due to adopting the upper envelope. -/
theorem original_binding_transports655 {e : ReadEntry} {q : OriginalOccurrence} {a : ArgumentRead}
    (written : ArgumentWritten e q a) (t : UpperTerminal655)
    (arg : t.parts.argument = a.call.argument)
    (window : sliceWritten e.file t.argumentAt t.parts.argument) :
    readBoundRow655 e t = some (fromOrdinaryRow655 a t.argumentAt) := by
  obtain ⟨cb,call,ctor,nm,n,f,c,decl,n',v,df,fn,c',body,op,_,_,ctorRead,declRead,cbRead,
    opRead,same,declOrder,fnOrder,opOrder,eq,windows⟩ := written
  have own : BoundRowWritten655 e t (fromOrdinaryRow655 a t.argumentAt) := by
    refine ⟨ctor,nm,n,f,c,decl,n',v,df,fn,c',body,op,?_,declRead,cbRead,opRead,
      same,declOrder,fnOrder,opOrder,?_,?_⟩
    · simpa only [boundConstructor655,arg,eq,packet] using ctorRead
    · simp only [eq,fromOrdinaryRow655,packet,boundRow655]
    · obtain ⟨_,_,a,b,c,d,operation⟩ := windows
      exact ⟨window,a,b,c,d,operation⟩
  exact (bound_row_exact655 _ _ _).mpr own

private theorem original_entry_window655
    {files : List OriginalFile} {q : OriginalOccurrence} {e : ReadEntry}
    (orig : EntryReadWritten files q.path e) {s : FileSite} {t : String}
    (window : sliceWritten e.file s t) : WindowInOriginal files t.toUTF8 s := by
  have one := orig.2.1
  have hm : e.file ∈ files.filter (fun x => x.path == q.path) := by simp [one]
  have path := beq_iff_eq.mp (List.mem_filter.mp hm).2
  exact ⟨e.file,by rw [window.1,path]; exact one,window.2.1,window.2.2.1,window.2.2.2⟩

theorem original_upper_argument_edges655
    {files : List OriginalFile} {q : OriginalOccurrence} {e : ReadEntry}
    (orig : EntryReadWritten files q.path e) {t : UpperTerminal655} {x : BoundRow655}
    (arg : BoundRowWritten655 e t x) (u v : RowKey) :
    (u,v) ∈ upperArgumentFlows655 x ↔
      AuthoredUpperArgumentFlow655 x u v ∧
      (∃ a : String, WindowInOriginal files a.toUTF8 (RowKeySite u)) ∧
      (∃ b : String, WindowInOriginal files b.toUTF8 (RowKeySite v)) := by
  constructor
  · intro edge
    have semantic := (upper_argument_flow_exact655 x u v).mp edge
    refine ⟨semantic,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w⟩ := arg
    obtain ⟨a,_,_,c,f,_⟩ := w
    cases semantic with
    | effect => exact ⟨⟨_,original_entry_window655 orig f⟩,⟨_,original_entry_window655 orig c⟩⟩
    | copy => exact ⟨⟨_,original_entry_window655 orig c⟩,⟨_,original_entry_window655 orig a⟩⟩
    | back => exact ⟨⟨_,original_entry_window655 orig a⟩,⟨_,original_entry_window655 orig c⟩⟩
  · exact fun w => (upper_argument_flow_exact655 x u v).mpr w.1

theorem checked_upper_source_row655 {files : List OriginalFile} {q : OriginalOccurrence}
    {s : UpperStatic655} {x : BoundRow655} {m : MemberChoice655}
    (accepted : checkPriority655 files q (.upper (.checked s x m)) = true) :
    (∀ u v, (u,v) ∈ upperArgumentFlows655 x ↔ AuthoredUpperArgumentFlow655 x u v ∧
      (∃ a : String, WindowInOriginal files a.toUTF8 (RowKeySite u)) ∧
      (∃ b : String, WindowInOriginal files b.toUTF8 (RowKeySite v))) ∧
    (∀ rows, UpperArgumentModel655 x rows ↔
      rows (upperSeed655 x) = x.body.seed ∧ GlobalModel (upperArgumentFlows655 x) rows) := by
  obtain ⟨f,front,_,answer⟩ := (checked_priority_exact655 _ _ _).mp accepted
  exact ⟨original_upper_argument_edges655 front.1 answer.2.2.1,upper_argument_model_exact655 x⟩

theorem accepted_collision_original655 {files : List OriginalFile} {q : OriginalOccurrence}
    {s : UpperStatic655} {x : BoundRow655} {field meth tag : UpperToken655}
    (accepted : checkPriority655 files q (.upper (.checked s x (.collision field meth tag))) = true) :
    WindowInOriginal files field.spelling.toUTF8 field.site ∧
    WindowInOriginal files meth.spelling.toUTF8 meth.site ∧
    readUpperWire655 (.checked s x (.collision field meth tag)) = none := by
  obtain ⟨f,front,_,answer⟩ := (checked_priority_exact655 _ _ _).mp accepted
  have tokens := answer.2.2.2.2
  exact ⟨original_entry_window655 front.1 (tokens _ List.mem_cons_self),
    original_entry_window655 front.1 (tokens _ (by simp [MemberChoice655.tokens])),rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
