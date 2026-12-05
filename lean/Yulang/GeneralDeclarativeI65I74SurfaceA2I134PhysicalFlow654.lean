import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ReleaseOrigins654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def RowKeySite : RowKey → FileSite
  | .seed s | .copiedSource s | .argument s | .head s | .binder s => s

/-- Six directional rules written as a relation on physical endpoint
kinds. In particular the covariant comparison never contributes its
reverse, and it is not a value-equality constraint. -/
inductive AuthoredFlow (p : InputRead) : RowKey → RowKey → Prop where
  | lower : AuthoredFlow p (.seed p.argument.callbackSite) (.copiedSource p.argument.constructorSite)
  | copy : AuthoredFlow p (.copiedSource p.argument.constructorSite) (.argument p.argument.argumentSite)
  | copyBack : AuthoredFlow p (.argument p.argument.argumentSite) (.copiedSource p.argument.constructorSite)
  | binder {h} : h ∈ p.loaded → AuthoredFlow p (.head h.headerSite) (.binder h.binderSite)
  | binderBack {h} : h ∈ p.loaded → AuthoredFlow p (.binder h.binderSite) (.head h.headerSite)
  | covariant {h} : h ∈ p.loaded → AuthoredFlow p (.argument p.argument.argumentSite) (.head h.headerSite)

theorem authored_flow_exact (p : InputRead) (u v : RowKey) :
    (u,v) ∈ rosterFlows p ↔ AuthoredFlow p u v := by
  constructor
  · intro e
    rcases List.mem_append.mp e with first | rest
    · simp only [commonFlows,List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with eq | eq | eq
      · cases Prod.mk.inj eq
        subst u v
        exact .lower
      · cases Prod.mk.inj eq
        subst u v
        exact .copy
      · cases Prod.mk.inj eq
        subst u v
        exact .copyBack
    · obtain ⟨h,mem,edge⟩ := List.mem_flatMap.mp rest
      simp only [headFlows,List.mem_cons,List.not_mem_nil,or_false] at edge
      rcases edge with eq | eq | eq
      · cases Prod.mk.inj eq
        subst u v
        exact .binder mem
      · cases Prod.mk.inj eq
        subst u v
        exact .binderBack mem
      · cases Prod.mk.inj eq
        subst u v
        exact .covariant mem
  · intro a
    cases a with
    | lower => simp [rosterFlows,commonFlows]
    | copy => simp [rosterFlows,commonFlows]
    | copyBack => simp [rosterFlows,commonFlows]
    | binder mem =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,by simp [headFlows]⟩)
    | binderBack mem =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,by simp [headFlows]⟩)
    | covariant mem =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,by simp [headFlows]⟩)

private theorem unique_orig_named (files : List OriginalFile) (f : OriginalFile)
    (n : String) (h : files.filter (fun x => x.path == n) = [f]) :
    files.filter (fun x => x.path == f.path) = [f] := by
  have mem : f ∈ files.filter (fun x => x.path == n) := by simp [h]
  have eq := beq_iff_eq.mp (List.mem_filter.mp mem).2
  rw [eq]
  exact h

private theorem slice_to_window {files : List OriginalFile} {f : OriginalFile} {s : FileSite}
    {t : String} (h : files.filter (fun x => x.path == f.path) = [f]) (w : sliceWritten f s t) :
    WindowInOriginal files t.toUTF8 s := by
  refine ⟨f,?_,w.2.1,w.2.2.1,w.2.2.2⟩
  rw [w.1]
  exact h

private theorem corresponding_image {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (corr : Corresponds P as bs) {b : β} (mem : b ∈ bs) : ∃ a, a ∈ as ∧ P a b := by
  induction as generalizing bs with
  | nil =>
    cases bs
    · simp at mem
    · contradiction
  | cons a rest ih =>
    cases bs with
    | nil => simp at mem
    | cons b' bs =>
      rcases List.mem_cons.mp mem with eq | tail
      · subst b'
        exact ⟨a,List.mem_cons_self,corr.1⟩
      · obtain ⟨x,m,h⟩ := ih corr.2 tail
        exact ⟨x,List.mem_cons_of_mem _ m,h⟩

private theorem roster_has_block {name : String} {sites : List (OriginalFile × Block)}
    {hs : List HeadRead} (roster : RosterWritten name sites hs) {h : HeadRead} (mem : h ∈ hs) :
    ∃ src ∈ sites, HeadWritten src.1 src.2 h := by
  induction roster with
  | nil => simp at mem
  | skip _ _ ih =>
    obtain ⟨src,m,p⟩ := ih mem
    exact ⟨src,List.mem_cons_of_mem _ m,p⟩
  | keep row _ ih =>
    rcases List.mem_cons.mp mem with eq | m
    · subst h
      exact ⟨_,List.mem_cons_self,row.1⟩
    · obtain ⟨src,hm,p⟩ := ih m
      exact ⟨src,List.mem_cons_of_mem _ hm,p⟩

/-- The loaded origin of a row head is available even if it was not
visible to selection. Header and binder windows have separate tags. -/
theorem original_head_and_binder_windows {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (origin : SourceIngress files q p) {h : HeadRead} (mem : h ∈ p.loaded) :
    (∃ text : String, WindowInOriginal files text.toUTF8 h.headerSite) ∧
      WindowInOriginal files ("'" ++ h.head.binder).toUTF8 h.binderSite := by
  obtain ⟨e,entry,_,roster,_⟩ := origin
  obtain ⟨src,source,first,ast,_,_,eq,header,binder⟩ := roster_has_block roster mem
  obtain ⟨child,present,sourceAt⟩ := List.mem_flatMap.mp source
  obtain ⟨b,_,pair⟩ := List.mem_map.mp sourceAt
  have sameFile := (Prod.mk.inj pair).1
  have assoc := entry.2.2.2.1
  obtain ⟨_,_,written⟩ := corresponding_image assoc present
  have uniqueFile := unique_orig_named files child.file (child.name ++ ".yu") written.2.2.2.1
  rw [sameFile] at uniqueFile
  refine ⟨⟨first,slice_to_window uniqueFile header⟩,?_⟩
  have name : h.head.binder = ast.binder := congrArg (fun v : HeadRead => v.head.binder) eq
  rw [name]
  exact slice_to_window uniqueFile binder

theorem original_actual_row_windows {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (origin : SourceIngress files q p) :
    WindowInOriginal files p.argument.body.text.toUTF8 p.argument.callbackSite ∧
    WindowInOriginal files p.argument.nominal.toUTF8 p.argument.constructorSite ∧
    WindowInOriginal files p.argument.call.argument.toUTF8 p.argument.argumentSite ∧
    WindowInOriginal files ("'" ++ p.argument.declaredBinder).toUTF8 p.argument.declarationSite ∧
    WindowInOriginal files ("'" ++ p.argument.declaredBinder).toUTF8 p.argument.fieldRowSite ∧
    (match p.argument.operationDecl,p.argument.body with
      | none,.pure => True
      | some (family,operation),.operation a b =>
        WindowInOriginal files a.toUTF8 family ∧ WindowInOriginal files b.toUTF8 operation
      | _,_ => False) := by
  obtain ⟨e,en,a,_,_⟩ := origin
  have uniqueFile := unique_orig_named files e.file q.path en.2.1
  unfold ArgumentWritten at a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,windows⟩ := a
  have ⟨_,arg,decl,field,ctor,cb,op⟩ := windows
  refine ⟨slice_to_window uniqueFile cb,slice_to_window uniqueFile ctor,slice_to_window uniqueFile arg,
    slice_to_window uniqueFile decl,slice_to_window uniqueFile field,?_⟩
  cases operation : p.argument.operationDecl <;> cases body : p.argument.body <;>
    simp only [OperationWindowsWritten,operation,body] at op ⊢
  · exact ⟨slice_to_window uniqueFile op.1,slice_to_window uniqueFile op.2⟩

theorem generated_row_edges_have_original_direction_and_bytes {files : List OriginalFile}
    {q : OriginalOccurrence} {p : InputRead} (origin : SourceIngress files q p)
    (u v : RowKey) :
    (u,v) ∈ rosterFlows p ↔
      AuthoredFlow p u v ∧
        (∃ tu : String, WindowInOriginal files tu.toUTF8 (RowKeySite u)) ∧
        (∃ tv : String, WindowInOriginal files tv.toUTF8 (RowKeySite v)) := by
  constructor
  · intro generated
    have edge := (authored_flow_exact p u v).mp generated
    refine ⟨edge,?_⟩
    obtain ⟨seed,ctor,arg,_,_,_⟩ := original_actual_row_windows origin
    cases edge with
    | lower => exact ⟨⟨_,seed⟩,⟨_,ctor⟩⟩
    | copy => exact ⟨⟨_,ctor⟩,⟨_,arg⟩⟩
    | copyBack => exact ⟨⟨_,arg⟩,⟨_,ctor⟩⟩
    | binder mem =>
      obtain ⟨h,b⟩ := original_head_and_binder_windows origin mem
      exact ⟨h,⟨_,b⟩⟩
    | binderBack mem =>
      obtain ⟨h,b⟩ := original_head_and_binder_windows origin mem
      exact ⟨⟨_,b⟩,h⟩
    | covariant mem =>
      exact ⟨⟨_,arg⟩,(original_head_and_binder_windows origin mem).1⟩
  · exact fun h => (authored_flow_exact _ _ _).mpr h.1

/-- There is no way for an authored reverse head-to-argument edge to
sneak in even when tokens, spans, or row names are equal. -/
theorem no_reverse_covariance (p : InputRead) (h a : FileSite) :
    (.head h,.argument a) ∉ rosterFlows p := by
  intro bad
  have wrong := (authored_flow_exact p _ _).mp bad
  cases wrong

/-- A source-generated comparison, if queried in the argument-to-head
direction, must refer to an actual loaded head and to the actual
argument site. This says nothing about which head is elected. -/
theorem covariant_source_only (p : InputRead) (a h : FileSite) :
    (.argument a,.head h) ∈ rosterFlows p ↔
      a = p.argument.argumentSite ∧ ∃ k ∈ p.loaded, h = k.headerSite := by
  constructor
  · intro rd
    cases (authored_flow_exact p _ _).mp rd with
    | covariant mem => exact ⟨rfl,_,mem,rfl⟩
  · rintro ⟨rfl,k,mem,rfl⟩
    exact (authored_flow_exact _ _ _).mpr (.covariant mem)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
