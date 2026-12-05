import Yulang.GeneralDeclarativeI65I74SurfaceA2I134StaticRows654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def staticRoles (e : ReadEntry) : List PackedBlock :=
  (e.core.filter (·.text.startsWith "role ")).map PackedBlock.literal

def staticEntryImpls (e : ReadEntry) : List ImplSlice :=
  e.core.filterMap readImplIntro

def staticChildSites (e : ReadEntry) : List (OriginalFile × Block) :=
  (sitesIn e).filter fun (_,b) => !b.text.startsWith "pub enum "

/-- Reuse the inherited lexical method reader on ordinary heads only.
A recognized row head never falls through after a failed row-body read. -/
def readStaticChild (s : OriginalFile × Block) : Option ImplMethods :=
  match readHead s.1 s.2 with
  | some _ => readRowImplMethods s.1 s.2
  | none => do
    let i ← readImplIntro s.2
    if i.introVis = .entryLocal then none else implMethods i.packed

def StaticChildWritten (s : OriginalFile × Block) (m : ImplMethods) : Prop :=
  RowImplMethodsWritten s.1 s.2 m ∨
    ((∀ h, ¬ HeadWritten s.1 s.2 h) ∧
       ∃ i,readImplIntro s.2 = some i ∧ i.introVis ≠ .entryLocal ∧ ImplRowWritten i.packed m)

theorem static_child_exact (s : OriginalFile × Block) (m : ImplMethods) :
    readStaticChild s = some m ↔ StaticChildWritten s m := by
  cases h : readHead s.1 s.2 with
  | none =>
    have none : ∀ p, ¬ HeadWritten s.1 s.2 p := by
      intro p hp
      have same := (head_exact _ _ _).mpr hp
      rw [h] at same
      contradiction
    have noRow : ¬ RowImplMethodsWritten s.1 s.2 m := by
      rintro ⟨p,_,_,src,_,_,_,_,_,_⟩
      exact none p src
    simp only [readStaticChild,h,StaticChildWritten,noRow,false_or]
    constructor
    · intro run
      obtain ⟨i,recognized,good⟩ := Option.bind_eq_some_iff.mp run
      split at good
      · contradiction
      · rename_i allowed
        exact ⟨none,i,recognized,allowed,(impl_row_exact _ _).mp good⟩
    · rintro ⟨_,i,recognized,allowed,body⟩
      simp [recognized,allowed,(impl_row_exact _ _).mpr body]
  | some p =>
    have notNone : ¬ (∀ p, ¬ HeadWritten s.1 s.2 p) := by
      intro no
      exact no p ((head_exact _ _ _).mp h)
    simp only [readStaticChild,h,StaticChildWritten,notNone,false_and,or_false,row_impl_methods_exact]

def readEntryImplMethods (i : ImplSlice) : Option ImplMethods :=
  implMethods i.packed

def EntryImplMethodsWritten (i : ImplSlice) (m : ImplMethods) : Prop :=
  ImplRowWritten i.packed m

theorem entry_impl_methods_exact (i : ImplSlice) (m : ImplMethods) :
    readEntryImplMethods i = some m ↔ EntryImplMethodsWritten i m :=
  impl_row_exact _ _

def readOriginalMethods (e : ReadEntry) : Option LoadedMethods := do
  let roles ← (staticRoles e).mapM roleMethods
  let own ← (staticEntryImpls e).mapM readEntryImplMethods
  let child ← (staticChildSites e).mapM readStaticChild
  return ⟨roles,own++child⟩

def OriginalMethodsWritten (e : ReadEntry) (m : LoadedMethods) : Prop :=
  Corresponds I133.RoleRowWritten (staticRoles e) m.roles ∧
  ∃ own child, Corresponds EntryImplMethodsWritten (staticEntryImpls e) own ∧
    Corresponds StaticChildWritten (staticChildSites e) child ∧ m.impls = own++child

theorem original_methods_exact (e : ReadEntry) (m : LoadedMethods) :
    readOriginalMethods e = some m ↔ OriginalMethodsWritten e m := by
  have a := map_read_exact roleMethods I133.RoleRowWritten role_row_exact (staticRoles e)
  have b := map_read_exact readEntryImplMethods EntryImplMethodsWritten entry_impl_methods_exact
    (staticEntryImpls e)
  have c := map_read_exact readStaticChild StaticChildWritten static_child_exact (staticChildSites e)
  constructor
  · intro source
    unfold readOriginalMethods at source
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at source
    obtain ⟨roles,rr,own,hr,child,cr,same⟩ := source
    cases Option.some.inj same
    exact ⟨(a _).mp rr,own,child,(b _).mp hr,(c _).mp cr,rfl⟩
  · rintro ⟨roles,own,child,hr,hc,eq⟩
    have join : (⟨m.roles,own++child⟩ : LoadedMethods) = m := by cases m; simp_all
    simp [readOriginalMethods,(a _).mpr roles,(b _).mpr hr,(c _).mpr hc,join]

structure OriginalStatic654 where
  call : RowCall
  callSite : FileSite
  methods : LoadedMethods
  faults : List MethodFault
  deriving DecidableEq, Repr

/-- The call is read at the original terminal ordinal, but there is no
requirement to obtain an argument's original constructor, a solver model
or a candidate. Footprints are those of original loaded files only. -/
def readOriginalStatic (files : List OriginalFile) (q : OriginalOccurrence) : Option OriginalStatic654 := do
  let e ← readEntry files q.path
  let b ← checkedCallBlock e q
  let call ← readCall b.text
  let m ← readOriginalMethods e
  if m.tokens.all (checksName files) then
    return ⟨call,b.origin,m,← methodFaults m⟩
  else none

def StaticInputsWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) : Prop :=
  ∃ e b, EntryReadWritten files q.path e ∧ CallWritten e q b ∧ readCall b.text = some p.call ∧
    p.callSite = b.origin ∧ OriginalMethodsWritten e p.methods ∧ LoadedTokenWindowsWritten files p.methods

def StaticAnswerWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) : Prop :=
  StaticInputsWritten files q p ∧ RolesBound p.methods ∧
    (∀ d, d ∈ p.faults ↔ MethodFaultWritten p.methods d) ∧
    (∀ d ∈ p.faults, FaultWindowsWritten files d)

/-- Complete coverage and source certification of the generated ordered
packet. The independent membership semantics does not pretend to require
an otherwise arbitrary reordering of diagnostics to be accepted. -/
theorem original_static_sound (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) (run : readOriginalStatic files q = some p) :
    StaticAnswerWritten files q p := by
  unfold readOriginalStatic at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨e,re,b,rb,c,rc,s,rs,rest⟩ := run
  split at rest
  · rename_i tokens
    obtain ⟨ds,rd,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    obtain ⟨bound,all⟩ := faults_sound_complete _ _ rd
    have windows : LoadedTokenWindowsWritten files s := fun n w =>
      (checks_name_exact _ _).mp (List.all_eq_true.mp tokens n w)
    exact ⟨⟨e,b,(direct_entry_exact _ _ _).mp re,(call_block_exact _ _ _).mp rb,rc,rfl,
      (original_methods_exact _ _).mp rs,windows⟩,bound,all,
      fun d md => fault_windows_from_roster files s d windows ((all d).mp md)⟩
  · contradiction

theorem original_static_complete (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) (h : StaticInputsWritten files q p) (bound : RolesBound p.methods) :
    ∃ ds, readOriginalStatic files q = some {p with faults := ds} ∧
      StaticAnswerWritten files q {p with faults := ds} := by
  obtain ⟨e,b,entry,call,written,span,roles,windows⟩ := h
  obtain ⟨ds,rd⟩ := faults_total p.methods bound
  have run : readOriginalStatic files q = some {p with faults := ds} := by
    have tokens := List.all_eq_true.mpr (fun n w => (checks_name_exact _ _).mpr (windows n w))
    simp [readOriginalStatic,(direct_entry_exact _ _ _).mpr entry,(call_block_exact _ _ _).mpr call,
      written,(original_methods_exact _ _).mpr roles,rd,span]
    exact List.all_eq_true.mp tokens
  exact ⟨ds,run,original_static_sound _ _ _ run⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
