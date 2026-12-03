import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Compose599
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Origins598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597

/-- A direct authored reference: neither the executable scan nor a
candidate/model enters the definition. Counts are calculated from
the separately enumerated written lists. -/
def writtenPrefixRecord (f : File) (q : Nat) (c : Call) (row : Located Stmt) : Prefix :=
  ⟨q,.root q (c.span row.span) :: (sourceItemOrigins f q c ++ sourceRecOrigins f),
    sourceEdges f q c,List.range (I116.authoredBaseRows f q c).length,
    List.range (sourceEdges f q c).length,[],sourceReservations f⟩

theorem exact_prefix_equals_written_record_at_its_actual_row
    {f : File} {q : Nat} {c : Call} {p : Prefix} {s : Located Stmt}
    (h : ExactPrefix f q c p) (loc : f.rows[q]? = some s) :
    p = writtenPrefixRecord f q c s := by
  obtain ⟨owner,⟨row,atRow,_,rows⟩,eqs,edges,_,eAddr,iAddr,steps,slots,_,_⟩ := h
  have hrow : row = s := Option.some.inj (atRow.symm.trans loc)
  subst row
  have firstAddr : p.eqAddresses = List.range (I116.authoredBaseRows f q c).length := by
    rw [eAddr,eqs]
  have secondAddr : p.edgeAddresses = List.range (sourceEdges f q c).length := by
    rw [iAddr,edges]
  cases p
  simp only [writtenPrefixRecord,Prefix.mk.injEq]
  exact ⟨owner,rows,edges,firstAddr,secondAddr,steps,slots⟩

theorem independent_written_record_has_all_exact_prefix_conditions
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Located Stmt}
    (auth : AuthoredFile b f) (loc : f.rows[q]? = some s) (tag : s.value = .call c) :
    ExactPrefix f q c (writtenPrefixRecord f q c s) := by
  have call : CallAt f q c := by simp [CallAt,atStmt,loc,tag]
  obtain ⟨p,_,ex⟩ := unchanged_scoped_s2_ordinary_source_lowering_holds b f q c auth call
  exact (exact_prefix_equals_written_record_at_its_actual_row ex loc) ▸ ex

/-- File and call are conclusions of a successful check, not caller
inputs. An exact reference witness implies acceptance as well. -/
theorem untrusted_prefix_certificate_iff_authored_file_call_and_exact_fields
    {b : ByteArray} {q : Nat} {p : Prefix} :
    checkPrefix b q p = true ↔
      ∃ (f : File) (c : Call), AuthoredFile b f ∧ CallAt f q c ∧ ExactPrefix f q c p := by
  constructor
  · intro ok
    have hit := checkPrefix_iff_output_of_the_same_original_bytes.mp ok
    obtain ⟨t,s,c,lex,loc,tag,h⟩ := lowerOriginal_iff_exact_original_ingress.mp hit
    have auth := (recoverLexicalTransfer_iff_original_reference.mp lex).1
    have call : CallAt t.file q c := by simp [CallAt,atStmt,loc,tag]
    exact ⟨t.file,c,auth,call,h.symm ▸ exact_original_prefix_from_one_lexical_transfer lex loc tag⟩
  · rintro ⟨f,c,auth,call,has⟩
    exact (original_check_iff_independent_exact_prefix auth call).mpr has

theorem untrusted_prefix_certificate_iff_whole_written_reference
    {b : ByteArray} {q : Nat} {p : Prefix} :
    checkPrefix b q p = true ↔
      ∃ (f : File) (c : Call) (s : Located Stmt),
        AuthoredFile b f ∧ f.rows[q]? = some s ∧ s.value = .call c ∧
        p = writtenPrefixRecord f q c s := by
  rw [untrusted_prefix_certificate_iff_authored_file_call_and_exact_fields]
  constructor
  · rintro ⟨f,c,auth,_,h⟩
    obtain ⟨s,loc,tag,_⟩ := h.2.1
    exact ⟨f,c,s,auth,loc,tag,exact_prefix_equals_written_record_at_its_actual_row h loc⟩
  · rintro ⟨f,c,s,auth,loc,tag,rfl⟩
    exact ⟨f,c,auth,by simp [CallAt,atStmt,loc,tag],
      independent_written_record_has_all_exact_prefix_conditions auth loc tag⟩

theorem written_check_rejects_any_change_to_the_ordered_addresses_or_blank_steps
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (bad : p.eqAddresses ≠ List.range (I116.authoredBaseRows f q c).length ∨
      p.edgeAddresses ≠ List.range (sourceEdges f q c).length ∨ p.preSteps ≠ []) :
    checkPrefix b q p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,eqs,edges,_,ea,ia,steps,_,_,_⟩ :=
    (original_check_iff_independent_exact_prefix auth call).mp h
  rcases bad with x | y | z
  · exact x (eqs ▸ ea)
  · exact y (edges ▸ ia)
  · exact z steps

theorem simultaneous_success_at_one_original_call_has_one_prefix
    {b : ByteArray} {q : Nat} {p r : Prefix}
    (hp : checkPrefix b q p = true) (hr : checkPrefix b q r = true) : p = r :=
  Option.some.inj ((checkPrefix_iff_output_of_the_same_original_bytes.mp hp).symm.trans
    (checkPrefix_iff_output_of_the_same_original_bytes.mp hr))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
