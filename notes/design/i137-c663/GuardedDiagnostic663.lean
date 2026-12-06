import PrefixWindows663

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Prefix663 I137Header662

def scopedPrefixInput663 (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any fun p =>
    (sourceSlices files p.call).any fun (pre,_) => incomingRootScoped pre.toList

private theorem any_some (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by cases o <;> simp

theorem prefix_input_exact663 (files : List OriginalFile) (q : OriginalOccurrence) :
    scopedPrefixInput663 files q = true ↔ GuardedPrefix663 files q := by
  simp only [scopedPrefixInput663,GuardedPrefix663,any_some]
  constructor
  · rintro ⟨p,pack,⟨pre,line⟩,slices,root⟩
    exact ⟨p,pre,line,(lexical_pack_exact _ _ _).mp pack,
      (slices_exact _ _ _ _).mp slices,(incoming_scoped_exact _).mp root⟩
  · rintro ⟨p,pre,line,pack,slices,root⟩
    exact ⟨p,(lexical_pack_exact _ _ _).mpr pack,(pre,line),
      (slices_exact _ _ _ _).mpr slices,(incoming_scoped_exact _).mpr root⟩

/-- Scope tightening is a diagnostic-only gate. The complete normal
result, including trace and wire, is passed back unmodified. -/
def runGuarded663 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let out ← runSealed662 files q
  match out with
  | .resolved _ => some out
  | .staticRejected _ => if scopedPrefixInput663 files q then some out else none

def checkGuarded663 (files : List OriginalFile) (q : OriginalOccurrence)
    (out : Pilot650) : Bool := decide (runGuarded663 files q = some out)

def DiagnosticGuardedWritten663 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) : Prop :=
  ∃ p s pre line, StaticWritten files q p s ∧ SlicesWritten files p.call pre line ∧
    pre.toList.getLast? = some '\n' ∧ ReadsScoped I137Prefix661.initial pre.toList I137Prefix661.initial ∧
    I137Terminal661.ByteLineWritten line ∧ WrittenSeal pre.toList ∧ ds ≠ [] ∧
    OrderedFaultsWritten s ds ∧ (∀ d ∈ ds, FaultWindowsWritten files d)

theorem same_written_prefix663 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    DiagnosticGuardedWritten663 files q ds ↔ DiagnosticSealed662 files q ds ∧ GuardedPrefix663 files q := by
  constructor
  · rintro ⟨p,s,pre,line,st,sl,lf,scope,term,mark,dsne,ord,win⟩
    apply And.intro _ ⟨p,pre,line,st.1,sl,lf,scope⟩
    exact ⟨p,s,pre,line,st,sl,⟨lf,forget_scope scope⟩,term,mark,dsne,ord,win⟩
  · rintro ⟨⟨p,s,pre,line,st,sl,_,term,mark,dsne,ord,win⟩,
        p',pre',line',pck,sl',lf,scope⟩
    have fixed := Option.some.inj (((lexical_pack_exact _ _ _).mpr st.1).symm.trans
      ((lexical_pack_exact _ _ _).mpr pck))
    subst p'
    have pair := Prod.mk.inj (Option.some.inj
      (((slices_exact _ _ _ _).mpr sl).symm.trans ((slices_exact _ _ _ _).mpr sl')))
    obtain ⟨same,_⟩ := pair
    subst pre'
    exact ⟨p,s,pre,line,st,sl,lf,scope,term,mark,dsne,ord,win⟩

theorem diagnostic_guarded_exact663 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkGuarded663 files q (.staticRejected ds) = true ↔ DiagnosticGuardedWritten663 files q ds := by
  rw [same_written_prefix663,← diagnostic_exact662,← prefix_input_exact663]
  cases h : runSealed662 files q with
  | none => simp [runGuarded663,checkGuarded663,checkSealed662,h]
  | some out =>
    cases out with
    | resolved a => simp [runGuarded663,checkGuarded663,checkSealed662,h]
    | staticRejected ds' =>
      by_cases yes : scopedPrefixInput663 files q = true <;>
        simp [runGuarded663,checkGuarded663,checkSealed662,h,yes]

theorem clean_guarded_exact663 (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    checkGuarded663 files q (.resolved a) = true ↔ checkPilot661 files q (.resolved a) = true := by
  rw [← resolved_exact662]
  cases h : runSealed662 files q with
  | none => simp [runGuarded663,checkGuarded663,checkSealed662,h]
  | some out =>
    cases out with
    | resolved a => simp [runGuarded663,checkGuarded663,checkSealed662,h]
    | staticRejected ds' =>
      by_cases yes : scopedPrefixInput663 files q = true <;>
        simp [runGuarded663,checkGuarded663,checkSealed662,h,yes]

/-- Unlike the comparison with a supplied CST, this statement is about
ordinary replacement of an already-unloaded payload in the exact
source entry. That replacement cannot change the scoped output. -/
theorem guarded_unloaded_exact663 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    runGuarded663 (replacePayload files path bytes) q = runGuarded663 files q := by
  have before := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have after := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have located : p.call.path = q.path := by
    obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := packed
    rw [fixed]
    rfl
  have skips : path ≠ p.call.path := by simpa only [located] using outside.1
  have prefixEq : scopedPrefixInput663 (replacePayload files path bytes) q =
      scopedPrefixInput663 files q := by
    simp only [scopedPrefixInput663,before,after,Option.any,sourceSlices,
      replaced_other_path_filter _ _ _ _ skips]
  simp only [runGuarded663,unloaded_exact662 _ _ _ _ _ _ _ loaded packed roster outside,prefixEq]

#print axioms prefix_input_exact663
#print axioms same_written_prefix663
#print axioms diagnostic_guarded_exact663
#print axioms clean_guarded_exact663
#print axioms guarded_unloaded_exact663

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
