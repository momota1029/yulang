import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectDemand604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Compose603

/-! The closed, unchanged S5b source-first contract. An exact first
observation is not a selection, write, field-following step or verdict. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA2Goal594
open SurfaceA1Goal570 (key itemType)
open S1 S1.File596 S5

private theorem run_written_demand_with_actual_head
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {s : Seat} {row : S3.TypedRow}
    {cl : GeneralDeclarations.Clause} {out : GeneralDeclarations.Equation}
    {outer : OuterRead}
    (run : rosterOriginal b q = some (p,[s]))
    (root : readUniqueRootOriginal b q = some (s,row))
    (req : row.declaration.requirements = [cl])
    (arg : cl.arguments = [.var (key s.implOwner)]) (stamp : cl.outputs = [out])
    (nonempty : collectChildHeads p.declarations cl.role ≠ [])
    (observed : readPreparedOuter p q = some outer) :
    runOriginal b q = some (.inspected ⟨q,s,cl.role,key s.implOwner,itemType q,cl.id,out.id⟩
      outer ((collectChildHeads p.declarations cl.role).map
        (fun (i,j,h) => ⟨i,j,h,compareOuter outer h⟩))) := by
  cases heads : collectChildHeads p.declarations cl.role with
  | nil => exact False.elim (nonempty heads)
  | cons first rest => simp [runOriginal,run,root,req,arg,stamp,heads,observed]

private theorem exact_original_singleton_reads_its_first_trace
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {s : Seat} {row : S3.TypedRow}
    (scope : SyntaxScope f)
    (roster : rosterOriginal b q = some (p,[s]))
    (root : readUniqueRootOriginal b q = some (s,row))
    (source : PreInspectionSource b f q c p s row) :
    ∃ trace, runOriginal b q = some trace ∧ ExactFirstInspection b f q c p [s] trace := by
  rcases source.root.writtenBoundary with ⟨d,atRow,noWhere,req,_⟩ | ⟨w,receipt⟩
  · have implAt : atStmt f s.implOwner = some (.impl d) := by simp [atStmt,atRow]
    exact ⟨.noWrittenWhere s,
      a_root_with_no_written_requirement_skips_the_actual_head_read roster root req,
      rfl,row,d,source,implAt,noWhere⟩
  · obtain ⟨d,cl,out,j,role,stamped,req,arg,outs,child,eq⟩ :=
      exact_written_child_receipt_yields_its_actual_demand_stamp source receipt
    subst d
    obtain ⟨j',role',cl',out',_,roleAt,req',clRole,_,_,_⟩ := receipt.typed
    have sameClause : cl' = cl := (List.cons.inj (req'.symm.trans req)).1
    subst cl'
    have table := source.exactRoster.prepared.declarations
    by_cases empty : collectChildHeads p.declarations cl.role = []
    · refine ⟨.noChildHead _,a_literal_demand_with_no_child_head_skips_the_actual_head_read
        roster root req arg outs empty,rfl,w,stamped,?_⟩
      rintro ⟨i,ord,h,v⟩ written
      have erased : WrittenAttempt f w ⟨i,ord,h,false⟩ := written
      have hit := (child_role_typed_roster_reads_exactly_its_written_ordinary_attempts
        scope roleAt table i ord h).mpr erased
      simp only [← clRole,empty,List.not_mem_nil] at hit
    · obtain ⟨outer,ran,exactOuter⟩ := first_outer_head_runner_reads_actual_prepared_original_item
        source.prepared source.exactRoster.prepared
      let marked := (collectChildHeads p.declarations cl.role).map
        (fun (i,ord,h) => (⟨i,ord,h,compareOuter outer h⟩ : Attempt))
      refine ⟨.inspected _ outer marked,
        run_written_demand_with_actual_head roster root req arg outs empty ran,
        rfl,w,stamped,exactOuter,?_,?_,?_⟩
      · intro nil
        exact empty (List.map_eq_nil_iff.mp nil)
      · intro a
        simpa only [marked,clRole] using
          computed_head_mark_iff_direct_written_attempt_and_truth scope roleAt table outer a
      · exact computed_child_marks_preserve_every_head_and_its_source_order table cl.role outer

/-- Complete the frozen canonical-source theorem without any supplied
roster, prepared model, chosen dictionary or successful report. -/
theorem unchanged_scoped_s5b_original_first_inspection_holds :
    ScopedS5bOriginalFirstInspection604 := by
  intro b f q c authored call
  obtain ⟨p,seats,roster,exactRoster⟩ :=
    unchanged_scoped_s5_original_list_roster_holds b f q c authored call
  by_cases single : ∃ s : Seat, seats = [s]
  · obtain ⟨s,rfl⟩ := single
    have accepted := roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,roster⟩
    obtain ⟨_,row,root,_⟩ := checked_singleton_original_roster_supplies_preinspection_source
      authored call accepted
    obtain ⟨p',actual,source⟩ := scoped_original_unique_root_supplies_one_preinspection_source
      authored call root
    have same : p = p' := congrArg Prod.fst (Option.some.inj (roster.symm.trans actual))
    subst p'
    obtain ⟨trace,ran,certified⟩ :=
      exact_original_singleton_reads_its_first_trace authored.2.1 roster root source
    exact ⟨p,[s],trace,roster,exactRoster,ran,certified⟩
  · have notSingle : ∀ s, seats ≠ [s] := fun s eq => single ⟨s,eq⟩
    exact ⟨p,seats,.noUniqueRoot,roster,exactRoster,
      empty_or_competing_ordinary_root_cannot_request_a_probe roster notSingle,notSingle⟩


/-- File-first soundness of the existing exact computed-trace checker.
The checked object contains neither a prepared model nor an output wire. -/
theorem accepted_original_first_trace_has_its_written_meaning
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : Trace}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkOriginalTrace b q t = true) :
    ∃ p seats, rosterOriginal b q = some (p,seats) ∧
      ExactOriginalRoster b f q c p seats ∧ ExactFirstInspection b f q c p seats t := by
  obtain ⟨p,seats,actual,roster,exactRoster,ran,meaning⟩ :=
    unchanged_scoped_s5b_original_first_inspection_holds b f q c auth call
  have trueRun := checking_original_trace_requires_exact_computed_head_and_order.mp checked
  have same := Option.some.inj (ran.symm.trans trueRun)
  exact ⟨p,seats,roster,exactRoster,same ▸ meaning⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
