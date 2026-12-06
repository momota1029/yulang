import Relocate669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666

theorem move_disjoint (d : Nat) (a b : Range) :
    disjoint (moveRange d a) (moveRange d b) ↔ disjoint a b := by
  simp [disjoint,moveRange]

theorem move_clear (d : Nat) (zs : List Range) (r : Range) :
    clearFor (zs.map (moveRange d)) (moveRange d r) = clearFor zs r := by
  apply Bool.eq_iff_iff.mpr
  rw [clear_exact,clear_exact]
  simp [move_disjoint]

theorem drop_at_shift (pre raw : Bytes) (i : Nat) :
    (pre++raw).drop (pre.length+i) = raw.drop i := by simp [← List.drop_drop]

theorem get_at_shift (pre raw : Bytes) (i : Nat) :
    (pre++raw)[pre.length+i]? = raw[i]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem has_marker_at_shift (pre raw needle : Bytes) (i : Nat) :
    occursAt (pre++raw) needle (pre.length+i) ↔ occursAt raw needle i := by
  simp [occursAt,Nat.add_assoc]

theorem marker_range_shift (needle : Bytes) (d i : Nat) :
    candidateRange needle (d+i) = moveRange d (candidateRange needle i) := by
  simp [candidateRange,moveRange,Nat.add_assoc]

theorem opener_at_shift (pre raw : Bytes) (w : Range) (zs : List Range) (i : Nat) :
    openerAfter (pre++raw) (moveRange pre.length w) (zs.map (moveRange pre.length)) (pre.length+i) =
      (openerAfter raw w zs i).map (pre.length + ·) := by
  unfold openerAfter
  simp only [Nat.add_assoc,drop_at_shift,get_at_shift]
  have clearSame (p : Nat) :
      clearFor (List.map (moveRange pre.length) zs) ⟨pre.length+i,pre.length+p⟩ =
         clearFor zs ⟨i,p⟩ := move_clear pre.length zs ⟨i,p⟩
  simp [clearSame,moveRange]

theorem no_opener_inside_inserted_prefix (pre raw : Bytes) (w : Range) (zs : List Range) (i : Nat)
    (h : i < pre.length) :
    openerAfter (pre++raw) (moveRange pre.length w) (zs.map (moveRange pre.length)) i = none := by
  have z : ¬ (moveRange pre.length w).lo ≤ i := by simp [moveRange]; omega
  simp [openerAfter,z]

theorem all_openers_relocate (pre raw : Bytes) (w : Range) (zs : List Range) :
    openers (pre++raw) (moveRange pre.length w) (zs.map (moveRange pre.length)) =
      (openers raw w zs).map (pre.length + ·) := by
  unfold openers
  rw [List.length_append,List.range_add,List.filterMap_append,List.filterMap_map,List.map_filterMap]
  have h : (List.range pre.length).filterMap
      (openerAfter (pre++raw) (moveRange pre.length w) (zs.map (moveRange pre.length))) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    exact no_opener_inside_inserted_prefix _ _ _ _ _ (List.mem_range.mp hi)
  rw [h,List.nil_append]
  apply congrArg (fun f => List.filterMap f (List.range raw.length))
  funext i
  exact opener_at_shift pre raw w zs i

def allowedCandidate (raw needle : Bytes) (w : Range) (zs : List Range) (i : Nat) : Bool :=
  decide (occursAt raw needle i) && clearFor zs (candidateRange needle i) &&
    decide (w.lo ≤ i ∧ i+needle.length ≤ w.hi)

theorem flatten_candidate_filter (raw needle : Bytes) (w : Range) (zs : List Range) :
    scopedCandidates raw needle w zs = (List.range raw.length).filter (allowedCandidate raw needle w zs) := by
  unfold scopedCandidates clearCandidates candidates allowedCandidate
  simp [List.filter_filter,Bool.and_assoc,Bool.and_comm]

theorem candidate_test_relocation (pre raw needle : Bytes) (w : Range) (zs : List Range) (i : Nat) :
    allowedCandidate (pre++raw) needle (moveRange pre.length w) (zs.map (moveRange pre.length))
        (pre.length+i) =
      allowedCandidate raw needle w zs i := by
  unfold allowedCandidate
  rw [marker_range_shift,move_clear]
  have same : decide (occursAt (pre++raw) needle (pre.length+i)) = decide (occursAt raw needle i) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using has_marker_at_shift pre raw needle i)
  rw [same]
  simp [moveRange,Nat.add_assoc]

theorem all_scoped_candidates_relocate (pre raw needle : Bytes) (w : Range) (zs : List Range) :
    scopedCandidates (pre++raw) needle (moveRange pre.length w) (zs.map (moveRange pre.length)) =
      (scopedCandidates raw needle w zs).map (pre.length + ·) := by
  rw [flatten_candidate_filter,flatten_candidate_filter,List.length_append,List.range_add,
    List.filter_append,List.filter_map]
  have h : (List.range pre.length).filter
      (allowedCandidate (pre++raw) needle (moveRange pre.length w) (zs.map (moveRange pre.length))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h
    have bound := List.mem_range.mp h
    have no : ¬ (moveRange pre.length w).lo ≤ i := by simp [moveRange]; omega
    simp [allowedCandidate,no]
  rw [h,List.nil_append]
  congr 1
  apply List.filter_congr
  intro i _
  exact candidate_test_relocation pre raw needle w zs i

theorem only_mapped (f : Nat → Nat) (xs : List Nat) :
    onlyNat (xs.map f) = (onlyNat xs).map f := by
  cases xs with
  | nil => rfl
  | cons x ys => cases ys <;> rfl

#print axioms move_disjoint
#print axioms move_clear
#print axioms drop_at_shift
#print axioms get_at_shift
#print axioms has_marker_at_shift
#print axioms marker_range_shift
#print axioms opener_at_shift
#print axioms no_opener_inside_inserted_prefix
#print axioms all_openers_relocate
#print axioms flatten_candidate_filter
#print axioms candidate_test_relocation
#print axioms all_scoped_candidates_relocate
#print axioms only_mapped


def moveTail (d : Nat) (p : FixedTailPlan) : FixedTailPlan :=
  ⟨p.nameKind,moveThree d p.spans⟩

theorem fixed_field_at_relocates (pre raw : Bytes) (w : Range) (o m : Nat) (zs : List Range)
    (nonzero : 0 < w.hi) :
    fixedFieldAt (pre++raw) (moveRange pre.length w) (pre.length+o) (pre.length+m)
      (zs.map (moveRange pre.length)) =
    (fixedFieldAt raw w o m zs).map (moveTail pre.length) := by
  have oldLast : (moveRange pre.length w).hi-1 = pre.length+(w.hi-1) := by
    unfold moveRange
    dsimp
    omega
  unfold fixedFieldAt
  simp only [Nat.add_assoc,drop_at_shift]
  cases lex : fixedName (raw.drop (m+2)) with
  | none => rfl
  | some part =>
    obtain ⟨k,b⟩ := part
    simp only [oldLast,get_at_shift,has_marker_at_shift,marker_range_shift,move_clear]
    simp [moveTail,moveThree,moveRange]

/-- When the inserted bytes end at a line boundary and the incoming
lexer remains accepted, the selector recomputes the same three physical
pieces at shifted coordinates. This does not transport any parse owner. -/
theorem fixed_source_plan_relocated (pre raw : Bytes) (p : FieldPacket)
    (bound : TerminalWindow.Boundary pre) (clean : IncomingWritten (pre++raw))
    (old : fixedSourcePlan raw = some p) :
    fixedSourcePlan (pre++raw) = some (moveField pre.length p) := by
  obtain ⟨head,win,⟨zs,trace,tags⟩,openers',mark,form⟩ := (fixed_source_plan_exact _ _).mp old
  have h : 0 < p.window.hi := by
    have o := (fixed_field_physical_source _ _ _ _ _ _ form).1
    have pos := o.2.2.2.2.2.1
    have last := o.2.2.2.2.2.2
    omega
  have r := (fixed_field_at_relocates pre raw p.window p.opener p.mark p.zones h)
  have tape := recomputed_tape_masks_relocate pre raw zs bound clean ((mask_tape_exact _ _).mpr trace)
  apply (fixed_source_plan_exact _ _).mpr
  refine ⟨terminal_my_relocated pre raw bound head,terminal_window_relocation pre raw _ _ bound win,?_,?_,?_,?_⟩
  · refine ⟨zs.map (moveZone pre.length),(mask_tape_exact _ _).mp tape,?_⟩
    simp [moveField,tags,List.map_map,Function.comp_def,moveZone]
  · simp only [moveField,all_openers_relocate,openers',List.map_cons,List.map_nil]
  · simp only [moveField,all_scoped_candidates_relocate,mark,List.map_cons,List.map_nil]
  · simpa [moveField,form,moveTail] using r

theorem full_raw_call_relocated (pre raw : Bytes) (out : FullCall)
    (bound : TerminalWindow.Boundary pre) (clean : IncomingWritten (pre++raw))
    (old : fullCall raw = some out) :
    fullCall (pre++raw) = some (moveCall pre.length out) := by
  obtain ⟨g,a⟩ := (full_call_exact _ _).mp old
  have plan := fixed_source_plan_relocated pre raw out.physical bound clean
    ((fixed_source_plan_exact _ _).mpr g)
  have e := full_at_rebase pre raw out.physical
  have found := (full_at_exact _ _ _).mpr a
  change (fixedSourcePlan (pre++raw)).bind (fullAt (pre++raw)) = some (moveCall pre.length out)
  simp [plan,e,found]

#print axioms fixed_field_at_relocates
#print axioms fixed_source_plan_relocated
#print axioms full_raw_call_relocated

end Dots.I137.C669
