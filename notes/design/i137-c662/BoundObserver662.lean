import Status662
import Joint662
import TerminalSeam661

namespace I137Observer662

/-- Tool-produced payload, deliberately without a caller-supplied target
coordinate. Failure to obtain projected recoveries remains explicit. -/
structure Projection662 where
  bindings : List Binding
  recoveries : Option (List Recovery)

end I137Observer662

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Observer662

/-- Producer type for a future trusted adapter. It consumes the entire
original file (path and raw UTF-8 bytes) directly. This is a parameter
of the experimental implementation, not an extra witness input to an
end user and not a theorem about which parser the implementation uses. -/
abbrev ObserverProducer662 := OriginalFile → Option Projection662

def targetOriginal662 (files : List OriginalFile) (q : OriginalOccurrence) : Option OriginalFile :=
  match files.filter (fun f => f.path == q.path) with
  | [f] => some f
  | _ => none

theorem target_original_iff662 (files : List OriginalFile) (q : OriginalOccurrence)
    (f : OriginalFile) :
    targetOriginal662 files q = some f ↔ files.filter (fun g => g.path == q.path) = [f] := by
  unfold targetOriginal662
  cases h : files.filter (fun g => g.path == q.path) with
  | nil => simp
  | cons g rest => cases rest <;> simp

/-- An audit entry that acquires a projection itself using original input,
rather than asking for a packet, CST, or recovery proof from the caller.
Exact byte identity arises by construction of the invocation, not by
testing an externally branded record. -/
def boundAudit662 (observe : ObserverProducer662) (files : List OriginalFile)
    (q : OriginalOccurrence) (ds : List MethodFault) : Bool :=
  (targetOriginal662 files q).any fun original =>
    (observe original).any fun projection =>
      combinedAudit662 files q ds projection.bindings projection.recoveries

private theorem option_true (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by
  cases o <;> simp [Option.any]

theorem bound_audit_exact662 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault) :
    boundAudit662 observe files q ds = true ↔
      ∃ f obs e, files.filter (fun a => a.path == q.path) = [f] ∧ observe f = some obs ∧
      DiagnosticSealed662 files q ds ∧ predict662 files q = some e ∧
      Predicted662 files q e ∧ SameOwner (span662 e.original) obs.bindings obs.recoveries e.spans := by
  simp only [boundAudit662,option_true,target_original_iff662,combined_audit_exact662]
  constructor
  · rintro ⟨f,one,obs,got,script,e,p,src,same⟩
    exact ⟨f,obs,e,one,got,script,p,src,same⟩
  · rintro ⟨f,obs,e,one,got,script,p,src,same⟩
    exact ⟨f,one,obs,got,script,e,p,src,same⟩

/-- A recorded comparison payload is never a lookup oracle. If the
chosen implementation does not actually produce it on this source, it
cannot be substituted into boundAudit. In the special case where the
producer yields no projection at all, acceptance is impossible. -/
theorem failed_original_observation_rejects662 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (h : ∀ f, files.filter (fun a => a.path == q.path) = [f] → observe f = none) :
    boundAudit662 observe files q ds = false := by
  cases e : boundAudit662 observe files q ds
  · rfl
  · obtain ⟨f,obs,_,one,got,_⟩ := (bound_audit_exact662 _ _ _ _).mp e
    rw [h f one] at got
    contradiction

/-- The observation is invoked on the same exact byte-bearing file after
an existing unused path is replaced. The effect holds even for an
arbitrary producer (because its actual argument is identical). -/
theorem bound_unread_same_input662 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu")
    (ds : List MethodFault) :
    boundAudit662 observe (replacePayload files path bytes) q ds =
       boundAudit662 observe files q ds := by
  have entry : targetOriginal662 (replacePayload files path bytes) q =
      targetOriginal662 files q := by
    simp only [targetOriginal662,replaced_other_path_filter _ _ _ _ outside.1]
  simp only [boundAudit662,entry,
    combined_audit_unread_inert662 _ _ _ _ _ _ _ loaded packed roster outside]

/-- Successful checking pins one actual input to the acquisition
boundary. This does not certify the producer implementation as Rust. -/
theorem bound_audit_observed_origin662 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (h : boundAudit662 observe files q ds = true) :
    ∃ f, targetOriginal662 files q = some f ∧ (observe f).isSome = true := by
  obtain ⟨f,obs,_,one,got,_⟩ := (bound_audit_exact662 _ _ _ _).mp h
  exact ⟨f,(target_original_iff662 _ _ _).mpr one,by rw [got]; rfl⟩

private theorem same_site_from_pack662 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (h : LexicalPackWritten files q p) :
    p.call.path = q.path ∧ p.call.row = q.row := by
  obtain ⟨r,_,pw⟩ := h
  obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := pw
  rw [fixed]
  exact ⟨rfl,rfl⟩

theorem prediction_matches_query662 {files : List OriginalFile} {q : OriginalOccurrence}
    {e : Expected662} (h : predict662 files q = some e) :
    e.original.path = q.path ∧ e.original.row = q.row := by
  obtain ⟨p,_,_,_,_,_,_,_,pk,_,_,_,_,_,eq,_⟩ := predict_has_original_windows h
  rw [eq]
  exact same_site_from_pack662 pk

/-- A passed comparison really asked its own reader for the complete
same original (prefix, accepted physical line, and final LF), with path
and lexical ordinal tied to the original query. Only the choice of the
reader implementation remains an explicitly named external boundary. -/
theorem acquired_bytes_are_exact_original662 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (h : boundAudit662 observe files q ds = true) :
    ∃ f obs e pre line, targetOriginal662 files q = some f ∧
      observe f = some obs ∧ predict662 files q = some e ∧
      f.bytes = (pre ++ line ++ "\n").toUTF8 ∧
      e.original.path = q.path ∧ e.original.row = q.row ∧
      SameOwner (span662 e.original) obs.bindings obs.recoveries e.spans := by
  obtain ⟨f,obs,e,one,got,_,pr,proof,owned⟩ := (bound_audit_exact662 _ _ _ _).mp h
  have addr := prediction_matches_query662 pr
  obtain ⟨p,_,pre,line,_,_,_,_,pk,sl,_⟩ := proof
  obtain ⟨g,forG,raw⟩ := slices_reconstruct sl
  rw [(same_site_from_pack662 pk).1] at forG
  have same := (List.cons.inj (one.symm.trans forG)).1
  subst g
  exact ⟨f,obs,e,pre,line,(target_original_iff662 _ _ _).mpr one,got,pr,raw,addr.1,addr.2,owned⟩

#print axioms target_original_iff662
#print axioms bound_audit_exact662
#print axioms failed_original_observation_rejects662
#print axioms bound_unread_same_input662
#print axioms bound_audit_observed_origin662
#print axioms prediction_matches_query662
#print axioms acquired_bytes_are_exact_original662

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

