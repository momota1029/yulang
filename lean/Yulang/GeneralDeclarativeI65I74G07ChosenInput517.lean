import Yulang.GeneralDeclarativeI65I74G07FindCheckedHeader517
import Yulang.GeneralDeclarativeI65I74G07SplitActualSlots517

set_option maxHeartbeats 23000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)

structure ChosenHeadInput517 (p : FullProblem) (q : I72.Request) where
  decl : Declaration
  candidate : AuthoredCandidate p.old.state.core q decl
  visibleOrdinal : Nat
  checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
    (authoredRegistry p.old.state.core.current).roles decl

def chosenHeadInput517 {p : FullProblem} {q : I72.Request} (h : OriginalHeadHeader517 p q) :
    ChosenHeadInput517 p q :=
  ⟨h.decl,h.origin.pick,h.origin.visibleOrdinal,h.checked⟩

def assembleChosenHead517 {p : FullProblem} {q : I72.Request} (x : ChosenHeadInput517 p q) :
    Option (OriginalHeadHeader517 p q) :=
  replayOriginalHeaderFromItsWinner517 x.visibleOrdinal x.candidate x.checked

structure SeparateChosenInputs517 (p : FullProblem) where
  chosenAt : (q : I72.Request) → Nat → Option (ChosenHeadInput517 p q)
  bodyAt : I72.Request → Nat → Option (List Nat)

def SeparateChosenInputs517.asSplit {p : FullProblem} (source : SeparateChosenInputs517 p) :
    SeparateOriginalInputs517 p :=
  ⟨fun q i => (source.chosenAt q i).bind assembleChosenHead517, source.bodyAt⟩

/-- A fresh roster derivation with the same actual selected candidate and
source addresses. All the event content is left on the original event. -/
theorem a_replayed_roster_replaces_only_the_certificate_not_the_old_event517
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q)
    (old : SelectedEvent508 (p := p) e) :
    ∃ fresh : SelectedEvent508 (p := p) e,
      assembleChosenHead517 (chosenHeadInput517 (cellHeader517 ⟨e,old⟩)) =
        some (cellHeader517 ⟨e,fresh⟩) := by
  let h := cellHeader517 (p:=p) ⟨e,old⟩
  obtain ⟨new,ran,eq,same,_,raw⟩ :=
    replay_an_original_header_from_its_real_selected_head_without_receiving_any_rival_tape517 h
  rcases new with ⟨d,tape,picked,origin,checked⟩
  change d = e.frame.decl at eq
  subst d
  change origin.pick = old.origin.pick at same
  change origin.rawOrdinal = old.origin.rawOrdinal at raw
  let fresh : SelectedEvent508 (p := p) e :=
    ⟨tape,picked,origin,raw.trans old.ordinal,
      (congrArg AuthoredCandidate.head same).trans old.head,
      ⟨checked,old.node.captures⟩,old.safeRaw⟩
  exact ⟨fresh,ran⟩

def ReadsChosenPhysicalSlot517 {p : FullProblem} (source : SeparateChosenInputs517 p)
    (row : PhysicalEvent509 p) : Prop :=
  ∃ i, source.chosenAt row.1 i = some (chosenHeadInput517 (cellHeader517 row.2)) ∧
    source.bodyAt row.1 i = some (bodyWordsOf517 row.2.1.frame)

theorem a_single_actual_winner_input_and_body_slot_produces_an_exact_event_with_fresh_roster517
    {p : FullProblem} (source : SeparateChosenInputs517 p) (row : PhysicalEvent509 p)
    (came : ReadsChosenPhysicalSlot517 source row) :
    ∃ fresh : SelectedEvent508 (p:=p) row.2.1,
      ReadsSeparateOriginalInputs517 source.asSplit ⟨row.1,row.2.1,fresh⟩ := by
  obtain ⟨i,head,body⟩ := came
  obtain ⟨fresh,replayed⟩ := a_replayed_roster_replaces_only_the_certificate_not_the_old_event517 row.2.1 row.2.2
  refine ⟨fresh,i,?_,body⟩
  simp only [SeparateChosenInputs517.asSplit,head,Option.bind_some,replayed]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
