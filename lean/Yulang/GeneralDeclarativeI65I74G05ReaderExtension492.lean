import Yulang.GeneralDeclarativeI65I74G05ReceiptOnlyReportReplay490

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def G05DecoderExtends492 (old new : G05LocalChecker487) : Prop :=
  ∀ i ord d token v, old i ord d token = some v → new i ord d token = some v

private def identityG05TokenMap492 : G05TokenMap490 := fun _ _ _ token _ => some token

private theorem successful_no_op_g05_single_token_map_cannot_change_any_byte492
    (p : FullProblem) (test : G05LocalChecker487) (i : Nat)
    {token out : Option (List Nat)}
    (produced : translateG05LocalToken490 p test identityG05TokenMap492 i token = some out) :
    out = token := by
  cases token with
  | none => exact (Option.some.inj produced).symm
  | some bytes =>
    cases located : rosterCell485 p i with
    | none => simp [translateG05LocalToken490,located] at produced
    | some cell =>
      obtain ⟨ord,d⟩ := cell
      cases seen : test i ord d bytes with
      | none => simp [translateG05LocalToken490,located,seen] at produced
      | some v =>
        exact (Option.some.inj (show some (some bytes) = some out by
          simpa [translateG05LocalToken490,located,seen,identityG05TokenMap492,Option.bind]
            using produced)).symm

private theorem successful_no_op_g05_token_list_map_cannot_change_an_authored_token492
    (p : FullProblem) (test : G05LocalChecker487) (offset : Nat)
    {tokens out : List (Option (List Nat))}
    (produced : translateG05LocalTokenList490 p test identityG05TokenMap492 offset tokens = some out) :
    out = tokens := by
  induction tokens generalizing out offset with
  | nil => exact (Option.some.inj produced).symm
  | cons token tail ih =>
    cases front : translateG05LocalToken490 p test identityG05TokenMap492 offset token with
    | none => simp [translateG05LocalTokenList490,front] at produced
    | some fresh =>
      cases back : translateG05LocalTokenList490 p test identityG05TokenMap492 (offset+1) tail with
      | none => simp [translateG05LocalTokenList490,front,back,Option.bind] at produced
      | some more =>
        have outHas : fresh::more = out := Option.some.inj
          (by simpa [translateG05LocalTokenList490,front,back,Option.bind] using produced)
        rw [←outHas,successful_no_op_g05_single_token_map_cannot_change_any_byte492 p test offset front,
          ih (offset+1) back]

/-- Extending a decoder on previously unsupported payloads preserves
any already accepted report on literally the same finite wire. -/
theorem a_g05_decoder_extension_preserves_accepted_reports_without_rewriting_any_local_token492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {left right : G05LocalChecker487}
    {wire : G05FiniteWitness487 n} {r : G05Report487 n}
    (dominates : G05DecoderExtends492 left right)
    (accept : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit left (.inr r) (.inr wire) = true) :
    checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit right (.inr r) (.inr wire) = true := by
  have lawful : G05TokenMapPreservesDecoded490 left right identityG05TokenMap492 :=
    fun i ord d token v seen => ⟨token,rfl,dominates i ord d token v seen⟩
  obtain ⟨out,handled,_,_,replayed⟩ :=
    a_usable_g05_token_map_outputs_an_accepted_wire_with_exactly_the_same_roots_and_candidate_tape490 lawful accept
  unfold translateG05WitnessTokens490 at handled
  cases made : translateG05LocalTokenList490 p left identityG05TokenMap492 0 wire.localTokens with
  | none => simp [made] at handled
  | some list =>
    have same := successful_no_op_g05_token_list_map_cannot_change_an_authored_token492 p left 0 made
    have eq : {wire with localTokens := list} = out := Option.some.inj (by simpa [made] using handled)
    have reconstruct : {wire with localTokens := list} = wire := by
      rw [same]
    rw [←eq, reconstruct] at replayed
    exact replayed

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
