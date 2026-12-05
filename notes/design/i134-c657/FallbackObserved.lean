import OpaqueReceiver657
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperGap657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C657Fallback
set_option maxRecDepth 34000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def entry : OriginalFile := ⟨"e.yu",(include_str "fixtures/fallback-entry.yu").toUTF8⟩
def child : OriginalFile := ⟨"h.yu",(include_str "fixtures/fallback-child.yu").toUTF8⟩
def files : List OriginalFile := [entry,child]
def q : OriginalOccurrence := ⟨"e.yu",7⟩

def fromChild : Block :=
  ⟨"our impl V ({w: 'a}) (A 'r):\n    our x.v y = \"\"",⟨"h.yu",0,0,47⟩⟩
def rowHead : HeadRead :=
  packetHead fromChild "our impl V ({w: 'a}) (A 'r):"
    ⟨.band,"V",.record "w" (.var "a"),"A","r"⟩

/-- Recover the actual child head and its empty where list, not a
candidate or a synthesized receiver type provided by the caller. -/
theorem fallback_literal_head657 :
    OriginalWhereWritten child fromChild rowHead [] ∧ FreshHead rowHead ∧
      rowHead.head.visibility.visible = true := by
  refine ⟨(original_where_exact _ _ _ _).mp ?_,by decide,rfl⟩
  cbv

theorem opaque_actual_head_selected657 (payload : Shape) :
    WhereElectionWritten (.record "w" payload) [(rowHead,[])] (.kept rowHead) := by
  have safe : ∀ h ∈ [rowHead], ∃ t, C657Opaque.OpaqueProbe "w" h.head.first t := by
    intro h c
    cases List.mem_singleton.mp c
    exact ⟨.captureOrMatch,.captureField "a"⟩
  have eq := C657Opaque.opaque_closed_where_invariant657 "w" [rowHead] safe payload (.cycle 0)
    (.kept rowHead)
  apply eq.mpr
  apply (where_election_exact _ _ _).mp
  cbv

def sourcePacket : Option (Frontier655 × UpperStatic655 × BoundRow655) := do
  let front ← readFrontier655 files q
  let st ← readUpperStatic655 files front.entry q
  let arg ← readBoundRow655 front.entry st.terminal
  return (front,st,arg)

def observed (p : Frontier655 × UpperStatic655 × BoundRow655) : Bool :=
  let (f,s,a) := p
  let headIsLoaded := (staticChildSites f.entry).any (fun v =>
    v.1.path == "h.yu" && (readHead v.1 v.2 == some rowHead))
  let methodIsDeclared :=
    match knownBinaryRole f.entry "V" with
    | [(_,r)] => r.arity == 2 && r.declaration.method == "v"
    | _ => false
  upperEnvelopeMarker f.parts.receiver && s.faults.isEmpty && headIsLoaded && methodIsDeclared &&
    a.nominal == rowHead.head.nominal && a.body.lower == ["E"] &&
    (match s.terminal.receiver with
    | .field fld => fld.field == "w" && s.terminal.parts.method == "v"
    | _ => false)

theorem actual_gap_roster_observed657 : sourcePacket.any observed = true := by cbv

/-- The old observer does not reach the role stage on this source,
despite a loaded, visible authored row whose receiver field is captured.
The standalone written visit is not a complete role-fallback implementation. -/
theorem actual_fallback_gap657 :
    runFinalView655 files q = none ∧
      ∃ f st arg fld, FrontierWritten655 files q f ∧
        UpperStaticWritten655 files f.entry q st ∧ BoundRowWritten655 f.entry st.terminal arg ∧
        observed (f,st,arg) = true ∧ st.terminal.receiver = .field fld ∧
        fld.field = "w" ∧ st.terminal.parts.method = "v" := by
  cases rd : sourcePacket with
  | none =>
    have h := actual_gap_roster_observed657
    simp [rd] at h
  | some p =>
    rcases p with ⟨f,st,arg⟩
    have h : observed (f,st,arg) = true := by
      simpa [rd] using actual_gap_roster_observed657
    have reads := rd
    unfold sourcePacket at reads
    obtain ⟨view,first,rest⟩ := Option.bind_eq_some_iff.mp reads
    obtain ⟨a,second,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,third,same⟩ := Option.bind_eq_some_iff.mp last
    cases Option.some.inj same
    have fW := (frontier_exact655 _ _ _).mp first
    have stW := (upper_static_exact655 _ _ _ _).mp second
    have argW := (bound_row_exact655 _ _ _).mp third
    cases r : st.terminal.receiver with
    | nominal n => simp [observed,r] at h
    | field fld =>
      have hs := h
      simp only [observed,r,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨⟨⟨marked,clear⟩,_⟩,_⟩,_⟩,_⟩,written,requested⟩ := hs
      have apart : fld.field ≠ st.terminal.parts.method := by rw [written,requested]; decide
      exact ⟨marked_upper_missing_field_no_final657 fW marked stW clear r apart,
        f,st,arg,fld,fW,stW,argW,h,r,written,requested⟩

#print axioms fallback_literal_head657
#print axioms opaque_actual_head_selected657
#print axioms actual_gap_roster_observed657

#print axioms actual_fallback_gap657
end C657Fallback
