import RawBridgeGap670

namespace Dots.I137.C671
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (MethodFault)

/-- A successful submission and its exact independent old scanner packet
are inseparable. The check constrains the ordered list, not membership. -/
theorem submitted_packet_matches_exact_old_scanner
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs : List MethodFault) (h : checkProjected port files q (.diagnostic fs) = true) :
    frozenFaults files q = some fs ∧ fs ≠ [] ∧ HeldHostMatch port files q := by
  obtain ⟨faults,ne,p,raw,handle,out,pack,atSite,orig,parsed,word⟩ :=
    (repaired_projected_diagnostic_exact _ _ _ _).mp
      ((projected_check_matches_repaired_execution _ _ _ _).mp h)
  exact ⟨faults,ne,p,raw,handle,out,pack,orig,parsed,atSite ▸ word⟩

theorem exact_scanner_plus_host_match_suffices
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs : List MethodFault) (h : frozenFaults files q = some fs)
    (ne : fs ≠ []) (host : HeldHostMatch port files q) :
    checkProjected port files q (.diagnostic fs) = true := by
  obtain ⟨p,raw,handle,out,pack,orig,parsed,word⟩ := host
  exact (projected_check_matches_repaired_execution _ _ _ _).mpr
    ((repaired_projected_diagnostic_exact _ _ _ _).mpr
      ⟨h,ne,p,raw,handle,out,pack,word.1,orig,parsed,word.1 ▸ word⟩)

theorem submitted_diagnostic_is_unique
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs gs : List MethodFault) (h : checkProjected port files q (.diagnostic fs) = true)
    (g : checkProjected port files q (.diagnostic gs) = true) : fs = gs :=
  Option.some.inj ((submitted_packet_matches_exact_old_scanner _ _ _ _ h).1.symm.trans
    (submitted_packet_matches_exact_old_scanner _ _ _ _ g).1)

theorem projected_submission_cannot_accept_swapped_faults
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (a b : MethodFault) (ne : a ≠ b)
    (h : checkProjected port files q (.diagnostic [a,b]) = true) :
    checkProjected port files q (.diagnostic [b,a]) = false := by
  cases s : checkProjected port files q (.diagnostic [b,a]) with
  | false => rfl
  | true =>
    have eq := submitted_diagnostic_is_unique _ _ _ _ _ h s
    exact False.elim (ne (List.cons.inj eq).1)

#print axioms submitted_packet_matches_exact_old_scanner
#print axioms exact_scanner_plus_host_match_suffices
#print axioms submitted_diagnostic_is_unique
#print axioms projected_submission_cannot_accept_swapped_faults
end Dots.I137.C671
