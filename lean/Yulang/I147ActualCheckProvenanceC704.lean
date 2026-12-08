import Yulang.I147ThunkNonEnumerationC704

/-! A separate proof that every actual fixed return is a packing of
a real public checker result, not just a scheme with a semantic field.
The special ground transfer retains the original one-port namespace. -/
namespace Yulang.I147.C704.Provenance

open Yulang.I142.C677 (Input)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Scheme Outcome)
open Yulang.I146.C698.Shared (Readback checked)
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C703

def HasActualCheck (r : Readback (Port n)) : Prop :=
  ∃ d : Draft n, checked d.allowed d.code = some r

theorem a_candidate_return_has_an_actual_check
    (cs : List (Unit → Option (Draft n))) (r : Readback (Port n))
    (got : ProgramReader.checkedCandidates cs = some r) : HasActualCheck r := by
  induction cs with
  | nil => cases got
  | cons next rest ih =>
    cases ready : next () with
    | none => exact ih (by simpa [ProgramReader.checkedCandidates,ProgramReader.readDraft,ready] using got)
    | some d =>
      cases see : checked d.allowed d.code with
      | none => exact ih (by simpa [ProgramReader.checkedCandidates,ProgramReader.readDraft,ready,see] using got)
      | some a =>
        have eq : a = r := by simpa [ProgramReader.checkedCandidates,ProgramReader.readDraft,ready,see] using got
        exact ⟨d,see.trans (congrArg some eq)⟩

theorem prior_has_actual_check (p : Program s n) (source : ResumePilot.admittedScope p = true)
    (r : Public p) (got : priorRead p source = some r) : HasActualCheck r.readback := by
  unfold priorRead at got
  split at got
  · contradiction
  · rename_i read exactRead
    have eq : read = r.readback := congrArg Public.readback (Option.some.inj got)
    exact a_candidate_return_has_an_actual_check _ _ (exactRead.trans (congrArg some eq))

theorem thunk_has_actual_check (i : Input 1)
    (w : {bs : List Bool // bs ≠ [] ∧ i = CapturedBatch.input bs})
    (r : Public (Program.ground (n := 1) i)) (got : ThunkScope.read i w = some r) :
    HasActualCheck r.readback := by
  unfold ThunkScope.read at got
  split at got
  · contradiction
  · rename_i read exactRead
    have eq : read = r.readback := congrArg Public.readback (Option.some.inj got)
    exact a_candidate_return_has_an_actual_check _ _ (exactRead.trans (congrArg some eq))

theorem scalar_has_actual_check (i : Input s) (r : Public (Program.ground (n := n) i))
    (got : scalarRead i = some r) : HasActualCheck r.readback := by
  unfold scalarRead at got
  split at got
  · contradiction
  · rename_i d _
    split at got
    · contradiction
    · rename_i rd cert
      have eq : rd = r.readback := congrArg Public.readback (Option.some.inj got)
      exact ⟨d,cert.trans (congrArg some eq)⟩

theorem value_let_has_actual_check (i : Input 1)
    (decode : {t : Yulang.I146.C702.Records.UseModel.Tree // i = Source.valueInput t})
    (r : Public (Program.ground (n := n) i)) (got : Source.readyValueLet i decode = some r) :
    HasActualCheck r.readback := by
  obtain ⟨t,rfl⟩ := decode
  unfold Source.readyValueLet at got
  dsimp only at got
  split at got
  · contradiction
  · rename_i rd cert
    have eq : rd = r.readback := congrArg Public.readback (Option.some.inj got)
    exact ⟨Source.valueDraft t,cert.trans (congrArg some eq)⟩

theorem family_has_actual_check (i : Yulang.I143.C689.SymbolicEntry.Input n) (f : Source.FamilyPlan i)
    (r : Public (Program.family (s := s) i)) (got : Source.readyFamily i f = some r) :
    HasActualCheck r.readback := by
  obtain ⟨table,term⟩ := i
  obtain ⟨m,t,sites,trace⟩ := f
  change Yulang.I146.C701.Send.Sites table at sites
  have same := congrArg SymbolicEntry.Input.ast trace
  change term = (m.input t sites).ast at same
  subst term
  change Source.canonicalFamilyRead m t sites = some r at got
  unfold Source.canonicalFamilyRead at got
  dsimp only at got
  split at got
  · contradiction
  · rename_i rd cert
    have eq : rd = r.readback := congrArg Public.readback (Option.some.inj got)
    exact ⟨FamilyBoundary.draft m t sites,cert.trans (congrArg some eq)⟩

inductive CertifiedPacking : (p : Program s n) → Scheme p → Prop
  | ordinary (rd : Public p) (check : HasActualCheck rd.readback) :
      CertifiedPacking p rd.scheme
  | transferred {i : Input s} (rd : Public (Program.ground (n := 1) i))
      (check : HasActualCheck rd.readback) :
      CertifiedPacking (Program.ground (n := n) i) (groundChoiceAtAnyPortCount rd).scheme

theorem a_public_map_can_only_select_the_actual_packed_readback {p : Program s n}
    (x : Option (Public p)) (cert : ∀ rd, x = some rd → HasActualCheck rd.readback)
    (c : Choice p) (got : x.map Public.choice = some c) : CertifiedPacking p c.scheme := by
  cases x with
  | none => cases got
  | some r =>
    have same : r.choice = c := Option.some.inj got
    subst c
    exact .ordinary r (cert _ rfl)

theorem lexical_selection_preserves_the_actual_check (i : Input s) (c : Choice (Program.ground (n := n) i))
    (got : checkedLexical i = some c) : CertifiedPacking _ c.scheme := by
  cases s with
  | zero => cases got
  | succ s =>
    cases s with
    | succ _ => cases got
    | zero =>
      simp only [checkedLexical] at got
      split at got
      · rename_i w first
        cases seen : ThunkScope.read i w with
        | none => simp [seen] at got
        | some r =>
          have eq : groundChoiceAtAnyPortCount r = c := by simpa [seen] using got
          subst c
          exact .transferred r (thunk_has_actual_check i w r seen)
      · rename_i first
        cases step : Source.decodeValueLet i with
        | none => simp [step] at got
        | some w =>
          simp only [step,Option.bind_some] at got
          exact a_public_map_can_only_select_the_actual_packed_readback _ (value_let_has_actual_check i w) c got

theorem every_selected_choice_packages_a_checked_public_readback (p : Program s n) (c : Choice p)
    (got : checkedChoice p = some c) : CertifiedPacking p c.scheme := by
  cases p with
  | ground i =>
    simp only [checkedChoice] at got
    split at got
    · rename_i inPrior
      exact a_public_map_can_only_select_the_actual_packed_readback _ (prior_has_actual_check _ inPrior) c got
    · split at got
      · exact a_public_map_can_only_select_the_actual_packed_readback _ (scalar_has_actual_check i) c got
      · exact lexical_selection_preserves_the_actual_check i c got
  | family i =>
    simp only [checkedChoice] at got
    split at got
    · rename_i inPrior
      exact a_public_map_can_only_select_the_actual_packed_readback _ (prior_has_actual_check _ inPrior) c got
    · cases source : Source.decodeFamily i with
      | none => simp [source] at got
      | some f =>
        simp only [source,Option.bind_some] at got
        exact a_public_map_can_only_select_the_actual_packed_readback _ (family_has_actual_check i f) c got

theorem every_actual_fixed_return_packages_a_checked_public_readback
    (p : Program s n) (a : Scheme p) (mem : a ∈ (Fixed.run p).results) : CertifiedPacking p a := by
  by_cases refuted : Yulang.I146.C700.Certified.negative p = true
  · simp [Fixed.run,Fixed.begin,Yulang.I146.C700.Certified.prepare,Fixed.resume,refuted,Outcome.results] at mem
  · by_cases gate : Fixed.accepts p = true
    · cases hit : checkedChoice p with
      | none => simp [Fixed.run,Fixed.begin,Yulang.I146.C700.Certified.prepare,Fixed.resume,
          refuted,gate,hit,Outcome.results] at mem
      | some c =>
        have same : a = c.scheme := by simpa [Fixed.run,Fixed.begin,Yulang.I146.C700.Certified.prepare,
          Fixed.resume,refuted,gate,hit,Outcome.results] using mem
        subst a
        exact every_selected_choice_packages_a_checked_public_readback p c hit
    · simp [Fixed.run,Fixed.begin,Yulang.I146.C700.Certified.prepare,Fixed.resume,refuted,gate,Outcome.results] at mem


theorem a_live_input_really_transitions_to_one_checked_scheme_without_losing_a_model
    (p : Program s n) (scope : Fixed.FPrime p)
    (typed : ∃ (v : Yulang.I144.C690.Interface.Valuation p), ∃ out,
      Yulang.I144.C690.Interface.Typed p v out) :
    let raw := Yulang.I144.C690.EntryPoint.original p
    ∃ a, Fixed.begin p = .deferred raw ∧ Fixed.run p = .returned [a] ∧
      CertifiedPacking p a ∧ ∀ v out, raw.Holds v out ↔ a.Up v out := by
  obtain ⟨a,first,result,exactly⟩ :=
    Fixed.inside_live_source_consumes_the_actual_packet_with_all_models p scope typed
  have h : a ∈ (Fixed.run p).results := by rw [result]; exact List.mem_singleton_self _
  exact ⟨a,first,result,every_actual_fixed_return_packages_a_checked_public_readback p a h,exactly⟩

end Yulang.I147.C704.Provenance
