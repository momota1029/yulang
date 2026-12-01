import Yulang.GeneralDeclarativeI65I74G07FlatFramePayload516
import Yulang.GeneralDeclarativeI65I74G07NormalizedActualReportChecks516
import Yulang.GeneralDeclarativeI65I74G07PhysicalCaptureTable510

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)

def separatedBodyCapture516 (n : Nat) : Capture :=
  if n = 10 then ⟨95,21,96⟩ else cap509 n

def separatedLeafBody516 : AuthoredBodyFrame393 core509 child509 :=
  {leafFrame509 with input := separatedBodyCapture516}

def separatedLeafEvent516 : Event problem509.old.state child509 :=
  ⟨separatedLeafBody516,leafHead509,fun i => Fin.elim0 i⟩

def separatedLeafSelection516 : SelectedEvent508 (p := problem509) separatedLeafEvent516 :=
  ⟨leafTape509,⟨childSafe509,rfl,rfl⟩,⟨leafCandidate509,0,1,.here _ _,rfl,rfl⟩,
    rfl,rfl,⟨leafChecked509,by
      intro n used
      have read : separatedLeafBody516.names.input n = separatedBodyCapture516 n :=
        GeneralDeclarativeProducedNames325.exact_input
          (placed := GeneralDeclarativeFrameReadback325.placeById leaf509 leafFrame509.placement)
          (resolved := separatedBodyCapture516) leafChecked509 used
      change (separatedLeafBody516.names.input n).center = (cap509 n).center
      rw [read]
      change (separatedBodyCapture516 n).center = (cap509 n).center
      by_cases h : n = 10
      · subst n; rfl
      · simp [separatedBodyCapture516,h]⟩,childSafe509⟩

def separateHeadBodyTree516 : OriginalSelectedTree508 problem509 root509 fullDict509 :=
  .node parentEvent509 selectedParent509
    (.cons (.node separatedLeafEvent516 separatedLeafSelection516 .nil) .nil)

def exactSeparateHeadBodyAnchor516 :
    OriginalSelectedWriteAnchor515 ledger509 site509.key originalEndpoint509 originalEndpoint509
      actualUse509.key selectedResult509 :=
  ⟨rootSafe509,site509,actualUse509,fullDict509,separateHeadBodyTree516,rfl,rfl,rfl,rfl,rfl,rfl,
    actual_residual_values_are_independently_backed509,
    actual_named_where_of_the_counterexample_is_independent509.1,
    actual_named_where_of_the_counterexample_is_independent509.2⟩

theorem an_exact_original_leaf_can_have_distinct_head_and_body_capture_triples516 :
    10 ∈ leaf509.inputNames ∧
    separatedLeafBody516.input 10 ≠ cap509 10 ∧
    (separatedLeafBody516.input 10).center = (cap509 10).center ∧
    orderedCapture510 separatedLeafSelection516.origin.pick.head = some cap509 ∧
    exactTreeWrites508 separateHeadBodyTree516 = selectedResult509.writes := by
  refine ⟨by decide +kernel,?_,rfl,rfl,rfl⟩
  intro h
  have impossible : (95 : Nat) = 21 := congrArg Capture.lower h
  omega

theorem the_distinct_original_body_triple_is_preserved_by_the_numeric_footprint516 :
    (readLiteralFramePayload516 leaf509
      (flattenPositionalFrameWords516 (encodePositionalFrameWords516 separatedLeafBody516))).map
      (fun f => decodeInputFootprint516 f 10) = some (separatedLeafBody516.input 10) := by
  change (readLiteralFramePayload516 separatedLeafBody516.decl
    (flattenPositionalFrameWords516 (encodePositionalFrameWords516 separatedLeafBody516))).map
      (fun f => decodeInputFootprint516 f 10) = _
  rw [literal_payload_without_extra_words_recovers_the_exact_finite_footprint516]
  exact congrArg some (decoding_finite_captures_keeps_all_original_input_binders516
    separatedLeafBody516 10 (by decide +kernel))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
