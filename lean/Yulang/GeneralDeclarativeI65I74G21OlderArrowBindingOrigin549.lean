import Yulang.GeneralDeclarativeI65I74G21OlderResolvedRowOrigin549
import Yulang.GeneralDeclarativeI65I74G21ResolvedBindingEvidence549

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)

def readOlderResolvedArrow (payloads : Nat → Option GroundPayloadCode)
    (rowSource : Nat → Option ResolvedEffectTree) :
    TyTerm Nat → Option ResolvedArrowBinding
  | .arrow a r b s => do
      let input ← readFrameGroundPayload payloads a
      let output ← readFrameGroundPayload payloads b
      let incoming ← readOlderResolvedRow rowSource r
      let outgoing ← readOlderResolvedRow rowSource s
      pure ⟨input,output,incoming,outgoing⟩
  | _ => none

theorem an_older_written_arrow_is_reified_only_with_its_original_meaning_and_both_rows_closed
    (payloads : Nat → Option GroundPayloadCode) (rows : Nat → Option ResolvedEffectTree)
    {old : AuthoredAssignment541} (payloadOK : groundedValueFrame payloads old)
    (rowOK : OlderResolvedRowFrame rows old) {t : TyTerm Nat} {b : ResolvedArrowBinding}
    (got : readOlderResolvedArrow payloads rows t = some b) :
    t.eval CommonNominalFullCarrier.model old = b.meaning ∧
      AllOccurrencesResolved b.incoming ∧ AllOccurrencesResolved b.outgoing := by
  cases t with
  | arrow a r c s =>
    unfold readOlderResolvedArrow at got
    obtain ⟨input,hi,rest₁⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨output,ho,rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
    obtain ⟨incoming,hr,rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
    obtain ⟨outgoing,hs,done⟩ := Option.bind_eq_some_iff.mp rest₃
    cases Option.some.inj done
    obtain ⟨inRow,inClosed⟩ := reading_old_row_variables_never_uses_current_free_rows rows rowOK r hr
    obtain ⟨outRow,outClosed⟩ := reading_old_row_variables_never_uses_current_free_rows rows rowOK s hs
    refine ⟨?_,inClosed,outClosed⟩
    change CommonNominalFullCarrier.arrow (a.eval CommonNominalFullCarrier.model old)
        (r.eval CommonNominalFullCarrier.model old) (c.eval CommonNominalFullCarrier.model old)
        (s.eval CommonNominalFullCarrier.model old) =
      CommonNominalFullCarrier.arrow input.meaning incoming.row output.meaning outgoing.row
    rw [inRow,outRow,
      certified_codes_for_written_variables_survive_original_row_replacement payloads payloadOK
        (fun _ => rfl) a input hi,
      certified_codes_for_written_variables_survive_original_row_replacement payloads payloadOK
        (fun _ => rfl) c output ho]
  | _ => cases got

theorem a_non_arrow_origin_cannot_mint_a_finite_arrow_binding
    (payloads : Nat → Option GroundPayloadCode) (rows : Nat → Option ResolvedEffectTree)
    (t : TyTerm Nat)
    (notArrow : ∀ a r b s, t ≠ .arrow a r b s) :
    readOlderResolvedArrow payloads rows t = none := by
  cases t with
  | arrow a r b s => exact False.elim (notArrow a r b s rfl)
  | _ => rfl

end Yulang.G21OriginalKind535.FixedEffect545
