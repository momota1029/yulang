import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCertificates585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootBody585

/-! Complete positive selection at the original, limited recursive
surface boundary. The proof uses the actual static guards, not a caller
assumption that the declaration flags succeed. No final NFR wire or
legacy raw-head trace is produced here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583

theorem every_original_routed_row_is_confirmed
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {row : Row}
    (sc : SyntaxScope f) (es : ExactStage f q c p st)
    (orig : OriginalRow f q c root p st a s row) :
    confirmed row.mark = true := by
  obtain ⟨rg,_,ni,_,_,_,_,_,_,mark⟩ := orig
  have h := every_written_stage_entry_is_certified sc es ni
  cases e : row.mark <;> simp [e,confirmed,h] at mark ⊢

theorem exact_independent_election_iff_computed_recursive_route
    {f : File} {q root : Nat} {name : String} {c : Call} {t : Tape} {p : TypedPrefix}
    {r : RecTyping} {out : Routing} {sel : Election}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (run : routeWrittenSolvedRoot t = some out) :
    Selects f c sel ↔ ∃ j, sel = ⟨j,none⟩ ∧ out.outcome = .uniqueWhereFree j := by
  obtain ⟨a,s,st,_,o,ran,_,_,es,_,_,_,addrs,orig,fits⟩ :=
    actual_written_root_routes_exactly sc ca em rt raw
  have e := Option.some.inj (ran.symm.trans run)
  subst o
  exact selected_source_iff_actual_unique_where_free_when_confirmed sc rt raw es addrs orig fits
    (fun row mem => every_original_routed_row_is_confirmed sc es (orig row mem))

theorem a_reached_authored_where_is_not_an_old_positive_election
    {f : File} {q root : Nat} {name : String} {c : Call} {t : Tape} {p : TypedPrefix}
    {r : RecTyping} {out : Routing} {probes : List Probe}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (run : routeWrittenSolvedRoot t = some out) (hit : out.outcome = .reachedK2 probes) :
    ¬ ∃ sel, Selects f c sel := by
  rintro ⟨sel,has⟩
  obtain ⟨j,_,outcome⟩ := (exact_independent_election_iff_computed_recursive_route sc ca em rt raw run).mp has
  rw [hit] at outcome
  contradiction

private theorem dictionaries_at_the_same_where_free_source_election_are_equal
    {f : File} {j : Nat} {a b : CommonRoleOutermostResolver.Dictionary}
    (ha : Ids f ⟨j,none⟩ a) (hb : Ids f ⟨j,none⟩ b) : a = b := by
  obtain ⟨src,d,ha,e⟩ := ha
  obtain ⟨src',d',hb,e'⟩ := hb
  have same : src = src' := (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).2
  rw [same] at e
  exact e.trans e'.symm

/-- Every independent positive recursive choice gets its own computed
root result and the same located source body. This is completeness up
to the output-free selected-body receipt, not the final two-case NFR. -/
theorem every_positive_recursive_source_dictionary_gets_its_original_body
    {f : File} {q root : Nat} {c : Call} {name n : String} {arg : Nat}
    {d : CommonRoleOutermostResolver.Dictionary}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root name)
    (operand : c.item.value = .recCall n arg) (positive : SelectsDictionary f c d) :
    ∃ t p st out rep j, Emit574.emit f q = some t ∧ Lower576.lower t = some p ∧
      Lower578.lower t = some st ∧ routeWrittenSolvedRoot t = some out ∧
      out.outcome = .uniqueWhereFree j ∧ positiveReportAt p st j = some rep ∧
      ExactSelectedReport f c ⟨j,none⟩ d rep := by
  let t := Emit574.emittedTape f q
  have tape := Emit574.executable_tape_has_every_original_field sc ca
  have emit : Emit574.emit f q = some t := rfl
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca tape operand
  obtain ⟨_,_,_,_,out,run,_,_,_,_,_,_,_,_,_⟩ :=
    actual_written_root_routes_exactly sc ca emit rt raw
  obtain ⟨sel,source,dict⟩ := positive
  obtain ⟨j,rfl,h⟩ := (exact_independent_election_iff_computed_recursive_route sc ca emit rt raw run).mp source
  obtain ⟨st,rep,lower,produced,independent⟩ :=
    positive_route_has_actually_selected_the_located_body sc ca emit rt raw run h
  have same := dictionaries_at_the_same_where_free_source_election_are_equal independent.2.1 dict
  exact ⟨t,p,st,out,rep,j,emit,raw.executablePrefix,lower,run,h,produced,same ▸ independent⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
