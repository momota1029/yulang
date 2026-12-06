import Yulang.I137C661Prefix
import Yulang.I137C661TokenLex
import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Inert651

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

/-- A separate, reversible physical reading of a UTF-8 byte range. -/
def decodeExact (b : ByteArray) : Option String := do
  let text ← String.fromUTF8? b
  if text.toUTF8 = b then some text else none

def Decodes (b : ByteArray) (text : String) : Prop :=
  String.fromUTF8? b = some text ∧ text.toUTF8 = b

theorem decode_exact (b : ByteArray) (text : String) :
    decodeExact b = some text ↔ Decodes b text := by
  unfold decodeExact Decodes
  constructor
  · intro h
    obtain ⟨t,e,q⟩ := Option.bind_eq_some_iff.mp h
    split at q
    · rename_i ht
      cases q
      exact ⟨e,ht⟩
    · contradiction
  · rintro ⟨d,e⟩
    exact Option.bind_eq_some_iff.mpr ⟨text,d,by rw [ite_eq_left e]⟩

def physicalEnd (f : OriginalFile) (site : FileSite) : Prop :=
  site.lo < site.hi ∧ site.hi + 1 = f.bytes.size ∧
    f.bytes.extract site.hi f.bytes.size = "\n".toUTF8

instance (f : OriginalFile) (site : FileSite) : Decidable (physicalEnd f site) := by
  unfold physicalEnd
  infer_instance

def sourceSlices (files : List OriginalFile) (site : FileSite) : Option (String × String) := do
  let [f] := files.filter (fun f => f.path == site.path) | none
  if physicalEnd f site then
    let left ← decodeExact (f.bytes.extract 0 site.lo)
    let line ← decodeExact (f.bytes.extract site.lo site.hi)
    some (left,line)
  else none

def SlicesWritten (files : List OriginalFile) (site : FileSite) (left line : String) : Prop :=
  ∃ f, files.filter (fun f => f.path == site.path) = [f] ∧
    physicalEnd f site ∧ Decodes (f.bytes.extract 0 site.lo) left ∧
    Decodes (f.bytes.extract site.lo site.hi) line

theorem slices_exact (files : List OriginalFile) (site : FileSite) (left line : String) :
    sourceSlices files site = some (left,line) ↔ SlicesWritten files site left line := by
  unfold sourceSlices SlicesWritten
  cases fs : files.filter (fun f => f.path == site.path) with
  | nil => simp
  | cons f rest =>
    cases rest with
    | cons g gs => simp
    | nil =>
      by_cases h : physicalEnd f site
      · simp only [h, ite_true, List.cons.injEq, and_true, exists_eq_left', true_and]
        change (decodeExact (f.bytes.extract 0 site.lo)).bind (fun x =>
          (decodeExact (f.bytes.extract site.lo site.hi)).bind (fun z => some (x,z))) =
            some (left,line) ↔ Decodes (f.bytes.extract 0 site.lo) left ∧
              Decodes (f.bytes.extract site.lo site.hi) line
        constructor
        · intro he
          obtain ⟨p,ep,he⟩ := Option.bind_eq_some_iff.mp he
          obtain ⟨s,es,he⟩ := Option.bind_eq_some_iff.mp he
          cases he
          exact ⟨(decode_exact _ _).mp ep,(decode_exact _ _).mp es⟩
        · rintro ⟨ep,es⟩
          exact Option.bind_eq_some_iff.mpr ⟨left,(decode_exact _ _).mpr ep,
            Option.bind_eq_some_iff.mpr ⟨line,(decode_exact _ _).mpr es,rfl⟩⟩
      · simp [h]

def readsAt (files : List OriginalFile) (site : FileSite) : Bool :=
  (sourceSlices files site).any (fun (left,line) =>
    I137Prefix661.incomingRoot left.toList && I137Terminal661.readLine line)

def AtWritten (files : List OriginalFile) (site : FileSite) : Prop :=
  ∃ left line, SlicesWritten files site left line ∧
    I137Prefix661.RootWritten left.toList ∧ I137Terminal661.ByteLineWritten line

private theorem option_any_exact (o : Option α) (pred : α → Bool) :
    o.any pred = true ↔ ∃ a, o = some a ∧ pred a = true := by
  cases o <;> simp [Option.any]

theorem at_exact (files : List OriginalFile) (site : FileSite) :
    readsAt files site = true ↔ AtWritten files site := by
  simp only [readsAt, AtWritten, option_any_exact]
  constructor
  · rintro ⟨⟨left,line⟩,sl,both⟩
    rw [Bool.and_eq_true,I137Prefix661.root_exact,I137Terminal661.written_line_exact] at both
    exact ⟨left,line,(slices_exact files site left line).mp sl,both⟩
  · rintro ⟨left,line,sl,lex,term⟩
    exact ⟨(left,line),(slices_exact files site left line).mpr sl,
      by rw [Bool.and_eq_true,I137Prefix661.root_exact,I137Terminal661.written_line_exact]; exact ⟨lex,term⟩⟩

def sourceGuard (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any (fun p => readsAt files p.call)

def OccurrenceWritten (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p, LexicalPackWritten files q p ∧ AtWritten files p.call

theorem occurrence_exact (files : List OriginalFile) (q : OriginalOccurrence) :
    sourceGuard files q = true ↔ OccurrenceWritten files q := by
  simp only [sourceGuard, OccurrenceWritten, option_any_exact, lexical_pack_exact, at_exact]

theorem guard_at_pack (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry)
    (h : LexicalPackWritten files q p) :
    sourceGuard files q = true ↔ AtWritten files p.call := by
  simp [sourceGuard,(lexical_pack_exact _ _ _).mpr h,Option.any,at_exact]

def runPilot661 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let out ← runPilot650 files q
  match out with
  | .resolved _ => some out
  | .staticRejected _ => if sourceGuard files q then some out else none

def checkPilot661 (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650) : Bool :=
  decide (runPilot661 files q = some out)

theorem resolved_iff (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    checkPilot661 files q (.resolved a) = true ↔ checkPilot650 files q (.resolved a) = true := by
  cases h : runPilot650 files q with
  | none => simp [checkPilot661,runPilot661,checkPilot650,h]
  | some old =>
    cases old with
    | resolved x => simp [checkPilot661,runPilot661,checkPilot650,h]
    | staticRejected ds =>
      by_cases g : sourceGuard files q = true <;>
        simp [checkPilot661,runPilot661,checkPilot650,h,g]

theorem diagnostic_iff (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault) :
    checkPilot661 files q (.staticRejected ds) = true ↔
      checkPilot650 files q (.staticRejected ds) = true ∧ OccurrenceWritten files q := by
  rw [← occurrence_exact]
  cases h : runPilot650 files q with
  | none => simp [checkPilot661,runPilot661,checkPilot650,h]
  | some old =>
    cases old with
    | resolved x => simp [checkPilot661,runPilot661,checkPilot650,h]
    | staticRejected d =>
      by_cases g : sourceGuard files q = true <;>
        simp [checkPilot661,runPilot661,checkPilot650,h,g]

/-- The revised diagnostic branch returns exactly the prior sequence, not
merely some sequence with the same membership. -/
theorem keeps_diagnostic_packet {files : List OriginalFile} {q : OriginalOccurrence}
    {ds : List MethodFault} (h : OccurrenceWritten files q)
    (old : runPilot650 files q = some (.staticRejected ds)) :
    runPilot661 files q = some (.staticRejected ds) := by
  simp [runPilot661,old,(occurrence_exact _ _).mpr h]

theorem replace_unloaded_equal661 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    runPilot661 (replacePayload files path bytes) q = runPilot661 files q := by
  have original := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have changed := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have located : p.call.path = q.path := by
    obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := packed
    rw [fixed]
    rfl
  have untouched : path ≠ p.call.path := by simpa only [located] using outside.1
  have gate : sourceGuard (replacePayload files path bytes) q = sourceGuard files q := by
    simp only [sourceGuard,original,changed,Option.any,readsAt,sourceSlices,
      replaced_other_path_filter _ _ _ _ untouched]
  simp only [runPilot661,replace_unloaded_full_pilot_equal650 _ _ _ _ _ _ _ loaded packed roster outside,gate]

#print axioms at_exact
#print axioms occurrence_exact
#print axioms resolved_iff
#print axioms diagnostic_iff
#print axioms keeps_diagnostic_packet
#print axioms replace_unloaded_equal661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
