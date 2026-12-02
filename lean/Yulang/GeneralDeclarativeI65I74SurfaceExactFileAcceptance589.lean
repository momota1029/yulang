import Yulang.GeneralDeclarativeI65I74SurfaceRunnerRawAddresses588
import Yulang.GeneralDeclarativeI65I74SurfaceRunnerActual588
import Yulang.GeneralDeclarativeI65I74SurfaceIndependentWire589

/-! A public authored File theorem derived from the unchanged C570
result. No change to the checker, the frozen goal, or language meaning. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588

theorem accepted_file_has_exact_independent_reference
    {f : File} {q : Nat} {c : Call} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ p, surfaceRunner588.lower f q = some p ∧ ExactReference f q c p r w := by
  obtain ⟨p,s,lp,same,rep,prob,marks⟩ := checked_original_file_uses_its_exact_lowered_problem sc ca ok
  obtain ⟨p',lp',_,recv,raw,steps⟩ := accepted_original_file_wire_reads_every_raw_address_in_order sc ca ok
  have e := Option.some.inj (lp'.symm.trans lp)
  subst p'
  exact ⟨p,lp,same,prob,⟨recv,raw,steps⟩,s,rep,marks⟩

theorem exact_independent_reference_is_accepted_by_file
    {f : File} {q : Nat} {c : Call} {p : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (lp : surfaceRunner588.lower f q = some p)
    (ref : ExactReference f q c p r w) :
    checkOriginalFile588 f q (.source r) (.source w) = true := by
  obtain ⟨s,rep,_⟩ := ref.2.2.2
  obtain ⟨p',r',w',lp',_,ok⟩ :=
    actual_independent_dictionary_gets_a_checked_original_file sc ca ⟨s,rep.1,rep.2.1⟩
  obtain ⟨p'',lp'',ref'⟩ := accepted_file_has_exact_independent_reference sc ca ok
  have eq := Option.some.inj (lp''.symm.trans lp)
  subst p''
  obtain ⟨er,ew⟩ := exact_reference_pair_is_unique ref ref'
  simpa [← er, ← ew] using ok

theorem file_gate_true_iff_exact_independent_reference
    {f : File} {q : Nat} {c : Call} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) :
    checkOriginalFile588 f q (.source r) (.source w) = true ↔
      ∃ p, surfaceRunner588.lower f q = some p ∧ ExactReference f q c p r w :=
  ⟨accepted_file_has_exact_independent_reference sc ca,
    fun ⟨_,lp,ref⟩ => exact_independent_reference_is_accepted_by_file sc ca lp ref⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
