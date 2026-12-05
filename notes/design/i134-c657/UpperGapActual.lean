import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperGap657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace C657UpperGap
set_option maxRecDepth 44000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def files : List OriginalFile :=
  [⟨"a.yu",(include_str "fixtures/small-missing-field.yu").toUTF8⟩]
def q : OriginalOccurrence := ⟨"a.yu",5⟩

def gap : Option (Frontier655 × UpperStatic655) := do
  let front ← readFrontier655 files q
  let st ← readUpperStatic655 files front.entry q
  return (front,st)
def recognized (t : Frontier655 × UpperStatic655) : Bool :=
  upperEnvelopeMarker t.1.parts.receiver && t.2.faults.isEmpty &&
    (match t.2.terminal.receiver with
    | .field fld => fld.field == "w" && t.2.terminal.parts.method == "v"
    | _ => false)

theorem gap_is_real : gap.any recognized = true := by cbv

theorem actual_missing_field_stays_unclassified657 :
    runFinalView655 files q = none ∧
      ∃ f st fld, FrontierWritten655 files q f ∧
        UpperStaticWritten655 files f.entry q st ∧ st.faults = [] ∧
        st.terminal.receiver = .field fld ∧ fld.field = "w" ∧ st.terminal.parts.method = "v" := by
  cases receive : gap with
  | none =>
    have not : gap.any recognized = true := gap_is_real
    simp [receive] at not
  | some t =>
    obtain ⟨f,st⟩ := t
    have invariant : recognized (f,st) = true := by
      have w := gap_is_real
      simpa [receive] using w
    have checked := receive
    unfold gap at checked
    obtain ⟨original,rf,second⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨stat,rs,same⟩ := Option.bind_eq_some_iff.mp second
    cases Option.some.inj same
    have fr := (frontier_exact655 _ _ _).mp rf
    have staticWitness := (upper_static_exact655 _ _ _ _).mp rs
    cases receiver : st.terminal.receiver with
    | nominal n => simp [recognized,receiver] at invariant
    | field fld =>
      have props : upperEnvelopeMarker f.parts.receiver = true ∧ st.faults = [] ∧
          fld.field = "w" ∧ st.terminal.parts.method = "v" := by
        simpa [recognized,receiver,Bool.and_eq_true,List.isEmpty_iff,and_assoc] using invariant
      obtain ⟨marked,cleared,a,b⟩ := props
      have absent : fld.field ≠ st.terminal.parts.method := by rw [a,b]; decide
      exact ⟨marked_upper_missing_field_no_final657 fr marked staticWitness cleared receiver absent,
        f,st,fld,fr,staticWitness,cleared,receiver,a,b⟩

#print axioms actual_missing_field_stays_unclassified657
end C657UpperGap
