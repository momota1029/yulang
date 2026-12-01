import Yulang.GeneralDeclarativeI65I74G07FlatFramePayload516
import Yulang.GeneralDeclarativeI65I74G07OriginalFrameExtraction516
import Yulang.GeneralDeclarativeI65I74G07FiniteFrameSameOriginalWrites516

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 CandidateTape TapedMatch SelectedHeadOrigin395 visible)
open GeneralDeclarativeProducedNames325 (exact_input)
open RetainedFull445 (FullProblem)

/-- Written candidate identity and evidence from the old scope.
Neither a body frame nor any output comes from this header. -/
structure OriginalHeadHeader517 (p : FullProblem) (q : I72.Request) where
  decl : Declaration
  tape : CandidateTape p.old.state.core q (visible p.old.state.core q)
  picked : TapedMatch p.old.state.core q tape decl
  origin : SelectedHeadOrigin395 (row := decl) tape
  checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
    (authoredRegistry p.old.state.core.current).roles decl

def headHeaderOf517 {p : FullProblem} {q : I72.Request} (f : OriginalSelectedFrame509 p q) :
    OriginalHeadHeader517 p q :=
  ⟨f.frame.decl,f.tape,f.picked,f.origin,f.checked⟩

def bodyFromSeparateFootprint517 {p : FullProblem} {q : I72.Request}
    (h : OriginalHeadHeader517 p q) (body : OriginalFrameFootprint516) :
    AuthoredBodyFrame393 p.old.state.core q :=
  ⟨h.origin.rawOrdinal,h.decl,h.origin.authored,h.origin.pick.inScope,
    decodePlacementFootprint516 body,decodeInputFootprint516 body⟩

def headerCenter517 {p : FullProblem} {q : I72.Request} (h : OriginalHeadHeader517 p q)
    (n : Nat) : Nat :=
  match h.origin.pick.head with
  | .ordered c _ => (c n).center
  | .joined event => event.actualValue

def bodyCentersAgree517 {p : FullProblem} {q : I72.Request}
    (h : OriginalHeadHeader517 p q) (body : OriginalFrameFootprint516) : Bool :=
  h.decl.inputNames.all (fun n => (decodeInputFootprint516 body n).center == headerCenter517 h n)

def frameFromSeparateFootprint517 {p : FullProblem} {q : I72.Request}
    (h : OriginalHeadHeader517 p q) (body : OriginalFrameFootprint516) :
    Option (OriginalSelectedFrame509 p q) :=
  let f := bodyFromSeparateFootprint517 h body
  if centers : bodyCentersAgree517 h body = true then
    some ⟨f,h.tape,h.picked,h.origin,rfl,h.checked,by
      have every : ∀ n ∈ h.decl.inputNames, (f.names.input n).center = headerCenter517 h n := by
        intro n hit
        have value := beq_iff_eq.mp (List.all_eq_true.mp (show (h.decl.inputNames.all _) = true from centers) n hit)
        exact (congrArg GeneralDeclarativeWhere319.Capture.center (exact_input h.checked hit)).trans value
      dsimp only [f,bodyFromSeparateFootprint517] at every ⊢
      cases e : h.origin.pick.head <;> simpa only [headerCenter517,e] using every⟩
  else none

def loadSplitCell517 {p : FullProblem} {q : I72.Request}
    (h : OriginalHeadHeader517 p q) (words : List Nat) :
    Option (ActualEventCell509 p q) :=
  (readLiteralFramePayload516 h.decl words).bind fun body =>
    (frameFromSeparateFootprint517 h body).bind realizeCheckedSelectedFrame509

theorem the_original_header_does_not_substitute_its_head_triples_for_the_body517
    {p : FullProblem} {q : I72.Request} (f : OriginalSelectedFrame509 p q) :
    bodyFromSeparateFootprint517 (headHeaderOf517 f) (captureOriginalFootprint516 f.frame) =
      restoreFiniteOriginalFrame516 f.frame := by
  rcases f with ⟨⟨ord,d,auth,inscope,pl,input⟩,tape,chosen,origin,slot,checked,centers⟩
  cases origin with
  | mk pick v raw stored atRaw authored =>
    change raw = ord at slot
    subst ord
    rfl

theorem separate_footprint_checks_exactly_its_centers_before_B6_replay517
    {p : FullProblem} {q : I72.Request} (h : OriginalHeadHeader517 p q)
    (body : OriginalFrameFootprint516) :
    (frameFromSeparateFootprint517 h body).isSome = true ↔
      ∀ n ∈ h.decl.inputNames, (decodeInputFootprint516 body n).center = headerCenter517 h n := by
  unfold frameFromSeparateFootprint517
  dsimp only
  split
  · rename_i centers
    simp only [Option.isSome_some,true_iff]
    intro n hn
    exact beq_iff_eq.mp (List.all_eq_true.mp (show (h.decl.inputNames.all _) = true from centers) n hn)
  · rename_i bad
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    intro yes
    exact bad (show bodyCentersAgree517 h body = true from
      List.all_eq_true.mpr (fun n hn => beq_iff_eq.mpr (yes n hn)))

theorem words_alone_cannot_bypass_the_actual_head_or_fabricate_B6_outputs517
    {p : FullProblem} {q : I72.Request} (h : OriginalHeadHeader517 p q) (words : List Nat)
    (cell : ActualEventCell509 p q) (run : loadSplitCell517 h words = some cell) :
    ∃ body, readLiteralFramePayload516 h.decl words = some body ∧
    ∃ selected, frameFromSeparateFootprint517 h body = some selected ∧
      selected.tape = h.tape ∧ selected.frame.placement = decodePlacementFootprint516 body ∧
      selected.frame.input = decodeInputFootprint516 body ∧
      realizeCheckedSelectedFrame509 selected = some cell := by
  obtain ⟨body,read,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨f,make,real⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨body,read,f,make,?_⟩
  simp only [frameFromSeparateFootprint517] at make
  split at make
  · cases Option.some.inj make
    exact ⟨rfl,rfl,rfl,real⟩
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
