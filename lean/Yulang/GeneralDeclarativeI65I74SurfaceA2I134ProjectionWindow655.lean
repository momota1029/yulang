import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayPhase655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

private def linesWithLF655 : List String → String
  | [] => ""
  | l :: ls => l ++ "\n" ++ linesWithLF655 ls

private theorem lines_with_lf655 (as bs : List String) (line : String) :
    "\n".intercalate (as ++ line :: bs) =
      linesWithLF655 as ++ "\n".intercalate (line :: bs) := by
  induction as with
  | nil => simp [linesWithLF655]
  | cons x xs ih =>
    cases xs with
    | nil => simp [linesWithLF655,String.intercalate_cons_cons]
    | cons y ys =>
      have e : "\n".intercalate (y :: (ys ++ line :: bs)) =
          linesWithLF655 (y :: ys) ++ "\n".intercalate (line :: bs) := ih
      simp only [List.cons_append,String.intercalate_cons_cons (t := x),e,linesWithLF655,String.append_assoc]

def projectedRhs655 (p : ProjectionAt) : String := (Rhs629.project p.binder p.member).emit

def projectionPrefix655 (d : Impl629) (p : ProjectionAt) : String :=
  linesWithLF655 ([d.header] ++ d.scopes.map Scope.emit ++
    (d.outputs.take p.outputOrdinal).map outLine) ++ I122.assocPrefix p.output

private theorem projected_rhs_declaration_cut655 (d : Impl629) (p : ProjectionAt)
    (mark : d.outputs[p.outputOrdinal]? = some (p.output,.project p.binder p.member)) :
    ∃ tail, (Decl629.impl d).emit = projectionPrefix655 d p ++ (projectedRhs655 p ++ tail) := by
  obtain ⟨bound,one⟩ := List.getElem?_eq_some_iff.mp mark
  have split := List.take_append_drop p.outputOrdinal d.outputs
  rw [List.drop_eq_getElem_cons bound,one] at split
  have lists : d.outputs.map outLine =
      (d.outputs.take p.outputOrdinal).map outLine ++
        outLine (p.output,.project p.binder p.member) ::
          (d.outputs.drop (p.outputOrdinal+1)).map outLine := by
    rw [← List.map_cons,← List.map_append,split]
  let first := [d.header] ++ d.scopes.map Scope.emit ++
    (d.outputs.take p.outputOrdinal).map outLine
  let after := (d.outputs.drop (p.outputOrdinal+1)).map outLine ++ d.body.toList.map bodyLine
  have shape : (Decl629.impl d).emit =
      "\n".intercalate (first ++ (I122.assocPrefix p.output ++ projectedRhs655 p) :: after) := by
    simp only [Decl629.emit,Impl629.lines,lists,List.append_assoc,List.cons_append,
      outLine,projectedRhs655,first,after]
  rw [shape,lines_with_lf655]
  cases w : after with
  | nil => exact ⟨"",by simp [projectionPrefix655,first,String.append_assoc]⟩
  | cons h ls =>
    exact ⟨"\n" ++ "\n".intercalate (h::ls),by
      rw [String.intercalate_cons_cons]
      simp only [projectionPrefix655,first,String.append_assoc]⟩

structure ProjectionWindow655 where
  declaration : Block
  rhs : FileSite
  deriving DecidableEq, Repr

def projection_site655 (b : Block) (d : Impl629) (p : ProjectionAt) : FileSite :=
  afterPrefix655 b.origin (projectionPrefix655 d p) (projectedRhs655 p)

def readProjectionWindow655 (files : List OriginalFile) (p : UpperProducer655) :
    Option ProjectionWindow655 := do
  let k ← p.lexical[p.projection.owner]?
  let .impl d := k.decl | none
  if d.outputs[p.projection.outputOrdinal]? =
       some (p.projection.output,.project p.projection.binder p.projection.member) then
    let site ← certifySlice files (projection_site655 k.original d p.projection) (projectedRhs655 p.projection)
    return ⟨k.original,site⟩
  else none

def ProjectionWindowWritten655 (files : List OriginalFile) (p : UpperProducer655)
    (w : ProjectionWindow655) : Prop :=
  ∃ k d, p.lexical[p.projection.owner]? = some k ∧ k.decl = .impl d ∧
    d.outputs[p.projection.outputOrdinal]? =
       some (p.projection.output,.project p.projection.binder p.projection.member) ∧
    w.declaration = k.original ∧ w.rhs = projection_site655 k.original d p.projection ∧
    WindowInOriginal files (projectedRhs655 p.projection).toUTF8 w.rhs

theorem projection_window_exact655 (files : List OriginalFile) (p : UpperProducer655)
    (w : ProjectionWindow655) :
    readProjectionWindow655 files p = some w ↔ ProjectionWindowWritten655 files p w := by
  constructor
  · intro rd
    unfold readProjectionWindow655 at rd
    obtain ⟨k,seen,rest⟩ := Option.bind_eq_some_iff.mp rd
    split at rest
    · rename_i d kind
      split at rest
      · rename_i pick
        obtain ⟨site,rr,same⟩ := Option.bind_eq_some_iff.mp rest
        cases Option.some.inj same
        obtain ⟨e,win⟩ := (certify_original_exact _ _ _ _).mp rr
        exact ⟨k,d,seen,kind,pick,rfl,e,win⟩
      · contradiction
    · contradiction
  · rintro ⟨k,d,slot,kind,pick,decl,loc,bytes⟩
    have correct := (certify_original_exact _ _ _ _).mpr ⟨loc,bytes⟩
    cases w
    dsimp only at decl correct
    simp [readProjectionWindow655,slot,kind,pick,correct,decl]

theorem original_upper_projection_window_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) :
    ∃ w, readProjectionWindow655 files p = some w ∧ ProjectionWindowWritten655 files p w := by
  obtain ⟨e,t,row,entry,source⟩ := pre
  have lex := source.1
  obtain ⟨stub,_,shape⟩ := lex
  obtain ⟨d,loc,pick⟩ := source.2.2.1.1
  have mapped : (p.lexical[p.projection.owner]?).map (·.decl) = some (.impl d) := by
    simpa [shape,producerView655] using loc
  cases found : p.lexical[p.projection.owner]? with
  | none => simp [found] at mapped
  | some k =>
    have kind : k.decl = .impl d := by simpa [found] using mapped
    obtain ⟨f,uniqueFile,origin,actual,_⟩ := actual_upper_prelude_decl655 files q p
      ⟨e,t,row,entry,source⟩ _ k found
    have original : WindowInOriginal files k.decl.emit.toUTF8 k.original.origin := by
      have m : f ∈ files.filter (fun x => x.path == q.path) := by simp [uniqueFile]
      have eq := beq_iff_eq.mp (List.mem_filter.mp m).2
      obtain ⟨name,lo,hi,_⟩ := origin
      exact ⟨f,by rw [name,eq]; exact uniqueFile,lo,hi,actual⟩
    have positive : 0 < (projectedRhs655 p.projection).utf8ByteSize := by
      simp only [projectedRhs655,Rhs629.emit,I122.TyRhs.emit,String.utf8ByteSize_append]
      have n : "list '".utf8ByteSize = 6 := rfl
      omega
    obtain ⟨tail,render⟩ := projected_rhs_declaration_cut655 d p.projection pick
    rw [kind] at original
    let o : ProjectionWindow655 := ⟨k.original,projection_site655 k.original d p.projection⟩
    have written : ProjectionWindowWritten655 files p o :=
      ⟨k,d,found,kind,pick,rfl,rfl,exact_lexical_subwindow655 original render positive⟩
    exact ⟨o,(projection_window_exact655 _ _ _).mpr written,written⟩

def retainedUpperOf655 (v : FinalView655) : Option UpperProducer655 :=
  match v.ruling with
  | .prior a => a.retained.producer
  | _ => none

def checkFinalProjection655 (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (w : ProjectionWindow655) : Bool :=
  checkFinalView655 files q v &&
    decide ((retainedUpperOf655 v).bind (readProjectionWindow655 files) = some w)

theorem checked_final_projection_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (w : ProjectionWindow655) :
    checkFinalProjection655 files q v w = true ↔
      FinalViewWritten655 files q v ∧
      ∃ p, retainedUpperOf655 v = some p ∧ ProjectionWindowWritten655 files p w := by
  simp only [checkFinalProjection655,Bool.and_eq_true,decide_eq_true_eq,
    checked_final_view_exact655,Option.bind_eq_some_iff,projection_window_exact655]

theorem final_upper_projection_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (accepted : FinalViewWritten655 files q v)
    {p : UpperProducer655} (inUpper : retainedUpperOf655 v = some p) :
    ∃ w, checkFinalProjection655 files q v w = true := by
  cases kind : v.ruling with
  | delayed d => simp [retainedUpperOf655,kind] at inUpper
  | prior a =>
    have retained := accepted.1
    rw [kind] at retained
    have verified : AttestedPriorityWritten655 files q a := retained
    have aOrig := retained_producer_origin655 verified.1 (by simpa [retainedUpperOf655,kind] using inUpper)
    obtain ⟨w,_,auth⟩ := original_upper_projection_window_total655 aOrig
    exact ⟨w,(checked_final_projection_exact655 _ _ _ _).mpr ⟨accepted,p,inUpper,auth⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
