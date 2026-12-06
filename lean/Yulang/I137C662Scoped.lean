import Yulang.I137C661Transport
import Yulang.I137C662Seal

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Header662

def SealedAt (files : List OriginalFile) (site : FileSite) : Prop :=
  ∃ pre line, SlicesWritten files site pre line ∧ WrittenSeal pre.toList

def sealedAt (files : List OriginalFile) (site : FileSite) : Bool :=
  (sourceSlices files site).any fun (pre,_) => readSeal pre.toList

def SealedInput (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p, LexicalPackWritten files q p ∧ SealedAt files p.call

def sealedInput (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any fun p => sealedAt files p.call

private theorem option_true (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by
  cases o <;> simp [Option.any]

theorem sealed_at_iff (files : List OriginalFile) (site : FileSite) :
    sealedAt files site = true ↔ SealedAt files site := by
  simp only [sealedAt,SealedAt,option_true]
  constructor
  · rintro ⟨⟨pre,line⟩,pair,ok⟩
    exact ⟨pre,line,(slices_exact _ _ _ _).mp pair,(read_seal_iff _).mp ok⟩
  · rintro ⟨pre,line,pair,ok⟩
    exact ⟨(pre,line),(slices_exact _ _ _ _).mpr pair,(read_seal_iff _).mpr ok⟩

theorem sealed_input_iff (files : List OriginalFile) (q : OriginalOccurrence) :
    sealedInput files q = true ↔ SealedInput files q := by
  simp only [sealedInput,SealedInput,option_true,lexical_pack_exact,sealed_at_iff]

/-- The exact source prefix is consumed only for the diagnostic, and is
computed from the input path/occurrence. The old clean path is untouched. -/
def runSealed662 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let out ← runPilot661 files q
  match out with
  | .resolved _ => some out
  | .staticRejected _ => if sealedInput files q then some out else none

def checkSealed662 (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650) : Bool :=
  decide (runSealed662 files q = some out)

/-- This relation uses one hidden pack and one original physical prefix.
No captured parse or a value representing header emptiness is a premise. -/
def DiagnosticSealed662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) : Prop :=
  ∃ p s pre line, StaticWritten files q p s ∧ SlicesWritten files p.call pre line ∧
    I137Prefix661.RootWritten pre.toList ∧ I137Terminal661.ByteLineWritten line ∧
    WrittenSeal pre.toList ∧ ds ≠ [] ∧ OrderedFaultsWritten s ds ∧
    (∀ d ∈ ds, FaultWindowsWritten files d)

theorem diagnostic_seal_same_source (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    DiagnosticSealed662 files q ds ↔ DiagnosticWritten files q ds ∧ SealedInput files q := by
  constructor
  · rintro ⟨p,s,pre,line,st,sl,lex,term,sealed,ne,order,windows⟩
    exact ⟨⟨p,s,st,⟨pre,line,sl,lex,term⟩,ne,order,windows⟩,⟨p,st.1,pre,line,sl,sealed⟩⟩
  · rintro ⟨⟨p,s,st,⟨pre,line,sl,lex,term⟩,ne,order,windows⟩,p',pck,pre',line',sl',sealed⟩
    have hp := Option.some.inj (((lexical_pack_exact _ _ _).mpr st.1).symm.trans
      ((lexical_pack_exact _ _ _).mpr pck))
    subst p'
    have pair := Option.some.inj (((slices_exact _ _ _ _).mpr sl).symm.trans
      ((slices_exact _ _ _ _).mpr sl'))
    have he := Prod.mk.inj pair
    exact ⟨p,s,pre,line,st,sl,lex,term,he.1.symm ▸ sealed,ne,order,windows⟩

theorem diagnostic_exact662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkSealed662 files q (.staticRejected ds) = true ↔ DiagnosticSealed662 files q ds := by
  rw [diagnostic_seal_same_source,← diagnostic_written_iff,← sealed_input_iff]
  cases h : runPilot661 files q with
  | none => simp [checkSealed662,runSealed662,checkPilot661,h]
  | some out =>
    cases out with
    | resolved a => simp [checkSealed662,runSealed662,checkPilot661,h]
    | staticRejected d =>
      by_cases f : sealedInput files q = true <;>
        simp [checkSealed662,runSealed662,checkPilot661,h,f]

theorem resolved_exact662 (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    checkSealed662 files q (.resolved a) = true ↔ checkPilot661 files q (.resolved a) = true := by
  cases h : runPilot661 files q with
  | none => simp [checkSealed662,runSealed662,checkPilot661,h]
  | some out =>
    cases out with
    | resolved a => simp [checkSealed662,runSealed662,checkPilot661,h]
    | staticRejected d =>
      by_cases f : sealedInput files q = true <;>
        simp [checkSealed662,runSealed662,checkPilot661,h,f]

/-- The new source envelope never changes the accepted static sequence. -/
theorem old_packet_stays662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) (sealed : SealedInput files q)
    (checked : checkPilot661 files q (.staticRejected ds) = true) :
    runSealed662 files q = some (.staticRejected ds) := by
  have old : runPilot661 files q = some (.staticRejected ds) := of_decide_eq_true checked
  simp [runSealed662,old,(sealed_input_iff _ _).mpr sealed]

theorem unloaded_exact662 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    runSealed662 (replacePayload files path bytes) q = runSealed662 files q := by
  have before := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have after := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have located : p.call.path = q.path := by
    obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := packed
    rw [fixed]
    rfl
  have skips : path ≠ p.call.path := by simpa only [located] using outside.1
  have sealed : sealedInput (replacePayload files path bytes) q = sealedInput files q := by
    simp only [sealedInput,before,after,Option.any,sealedAt,sourceSlices,
      replaced_other_path_filter _ _ _ _ skips]
  simp only [runSealed662,replace_unloaded_equal661 _ _ _ _ _ _ _ loaded packed roster outside,sealed]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
