import HeldRoot666
import TerminalWindow666

namespace Dots.I137.C666.OriginalWindowGuard
open OwnerShape HeldRoot TerminalWindow

structure Observation where
  sourcePath : String
  sourceBytes : Bytes
  entries : List Entry
  recovery : Option (List I137Observer662.Recovery)
  deriving Repr

def inspectOriginal (path : String) (raw : Bytes) (snapshot : Observation) : Option Triple :=
  if snapshot.sourcePath = path ∧ snapshot.sourceBytes = raw then do
    let (lo,hi) ← window raw
    checked snapshot.entries snapshot.recovery ⟨lo,hi⟩
  else none

/-- The receipt is compared to the original path and byte array. This
is not authentication of the data (children, marker flags, recoveries)
claimed by the receipt; actual same-parse acquisition is still required. -/
def OriginalWritten (path : String) (raw : Bytes) (snapshot : Observation) (result : Triple) : Prop :=
  snapshot.sourcePath = path ∧ snapshot.sourceBytes = raw ∧
    ∃ prelude body, Shape raw prelude body ∧
      Witness snapshot.entries snapshot.recovery ⟨prelude.length,prelude.length+body.length⟩ result

theorem inspect_original_exact (path : String) (raw : Bytes) (snapshot : Observation)
    (result : Triple) :
    inspectOriginal path raw snapshot = some result ↔ OriginalWritten path raw snapshot result := by
  constructor
  · intro h
    unfold inspectOriginal at h
    split at h
    · rename_i identity
      cases e : window raw with
      | none => simp [e] at h
      | some coord =>
        obtain ⟨lo,hi⟩ := coord
        simp [e] at h
        obtain ⟨p,b,shape,l,z⟩ := (window_has_exact_raw_line _ _ _).mp e
        subst lo
        subst hi
        exact ⟨identity.1,identity.2,p,b,shape,(checked_exact _ _ _ _).mp h⟩
    · contradiction
  · rintro ⟨hp,hb,p,b,shape,witness⟩
    have e := (window_has_exact_raw_line raw p.length (p.length+b.length)).mpr
      ⟨p,b,shape,rfl,rfl⟩
    simp [inspectOriginal,hp,hb,e,(checked_exact _ _ _ _).mpr witness]

theorem wrong_raw_always_rejected (path : String) (raw : Bytes) (snapshot : Observation)
    (different : snapshot.sourceBytes ≠ raw) : inspectOriginal path raw snapshot = none := by
  simp [inspectOriginal,different]

theorem wrong_path_always_rejected (path : String) (raw : Bytes) (snapshot : Observation)
    (different : snapshot.sourcePath ≠ path) : inspectOriginal path raw snapshot = none := by
  simp [inspectOriginal,different]

/-- Even if both copied arrays are changed together, only a supplied
observation is being checked. This theorem avoids promoting comparison
of two values to authenticity of an asserted parser output. -/
theorem equation_of_arrays_not_a_parser_theorem (path : String) (raw other : Bytes)
    (xs : List Entry) (r : Option (List I137Observer662.Recovery))
    (sameWindow : window raw = window other) :
    inspectOriginal path raw ⟨path,raw,xs,r⟩ =
    inspectOriginal path other ⟨path,other,xs,r⟩ := by
  simp [inspectOriginal,sameWindow]

#print axioms inspect_original_exact
#print axioms wrong_raw_always_rejected
#print axioms wrong_path_always_rejected
#print axioms equation_of_arrays_not_a_parser_theorem

end Dots.I137.C666.OriginalWindowGuard
