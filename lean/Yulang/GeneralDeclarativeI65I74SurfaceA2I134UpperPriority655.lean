import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperMember655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure UpperStatic655 where
  terminal : UpperTerminal655
  methods : LoadedMethods
  faults : List MethodFault
  deriving DecidableEq, Repr

def readUpperStatic655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence) :
    Option UpperStatic655 := do
  let t ← readTerminal655 e q
  let m ← readOriginalMethods e
  if m.tokens.all (checksName files) then some ⟨t,m,← methodFaults m⟩
  else none

def UpperStaticWritten655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence)
    (p : UpperStatic655) : Prop :=
  TerminalWritten655 e q p.terminal ∧ OriginalMethodsWritten e p.methods ∧
  LoadedTokenWindowsWritten files p.methods ∧ OrderedMethodFaults p.methods p.faults

theorem upper_static_exact655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence)
    (p : UpperStatic655) :
    readUpperStatic655 files e q = some p ↔ UpperStaticWritten655 files e q p := by
  constructor
  · intro rd
    simp only [readUpperStatic655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨t,tr,m,mr,rest⟩ := rd
    split at rest
    · rename_i keys
      obtain ⟨f,fr,same⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj same
      exact ⟨(terminal_exact655 _ _ _).mp tr,(original_methods_exact _ _).mp mr,
        fun token mem => (checks_name_exact _ _).mp (List.all_eq_true.mp keys token mem),
        (ordered_method_faults_exact _ _).mp fr⟩
    · contradiction
  · rintro ⟨t,m,keys,f⟩
    have rt := (terminal_exact655 _ _ _).mpr t
    have rm := (original_methods_exact _ _).mpr m
    have k := List.all_eq_true.mpr (fun n mem => (checks_name_exact _ _).mpr (keys n mem))
    have rf := (ordered_method_faults_exact _ _).mpr f
    cases p
    dsimp only at rt rm k rf
    simp only [readUpperStatic655,Option.bind_eq_bind,rt,rm,rf,k,Option.bind_some,ite_true]

theorem upper_static_fault_has_written_names655
    {files : List OriginalFile} {e : ReadEntry} {q : OriginalOccurrence} {p : UpperStatic655}
    (stat : UpperStaticWritten655 files e q p) (d : MethodFault) (mem : d ∈ p.faults) :
    FaultWindowsWritten files d := by
  have rd := (ordered_method_faults_exact _ _).mpr stat.2.2.2
  have faults := (faults_sound_complete _ _ rd).2 d
  exact fault_windows_from_roster files p.methods d stat.2.2.1 (faults.mp mem)

inductive UpperAnswer655 where
  | staticRejected (st : UpperStatic655)
  | checked (st : UpperStatic655) (row : BoundRow655) (member : MemberChoice655)
  deriving DecidableEq, Repr

def UpperAnswer655.choice : UpperAnswer655 → Option MemberChoice655
  | .staticRejected _ => none
  | .checked _ _ m => some m

/-- Even a collision may retain the checked source row packet, but it
does not have an interpreted consumer method or a row consumer wire. -/
def UpperAnswer655.callable : UpperAnswer655 → Bool
  | .checked _ _ (.field ..) | .checked _ _ (.companion ..) => true
  | _ => false

def runUpperBranch655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence) :
    Option UpperAnswer655 := do
  let st ← readUpperStatic655 files e q
  if st.faults.isEmpty then
    let row ← readBoundRow655 e st.terminal
    let member ← readLocatedChoice655 e st.terminal
    return .checked st row member
  else return .staticRejected st

def UpperAnswerWritten655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence) :
    UpperAnswer655 → Prop
  | .staticRejected st => UpperStaticWritten655 files e q st ∧ st.faults ≠ []
  | .checked st row m =>
    UpperStaticWritten655 files e q st ∧ st.faults = [] ∧ BoundRowWritten655 e st.terminal row ∧
    UpperChoiceWritten655 e st.terminal m ∧ MemberTokensWritten655 e.file m

theorem upper_branch_exact655 (files : List OriginalFile) (e : ReadEntry) (q : OriginalOccurrence)
    (p : UpperAnswer655) :
    runUpperBranch655 files e q = some p ↔ UpperAnswerWritten655 files e q p := by
  constructor
  · intro rd
    unfold runUpperBranch655 at rd
    obtain ⟨st,rr,rest⟩ := Option.bind_eq_some_iff.mp rd
    have stat := (upper_static_exact655 _ _ _ _).mp rr
    split at rest
    · rename_i clear
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
      obtain ⟨r,x,m,y,doneq⟩ := rest
      cases Option.some.inj doneq
      have out := (located_choice_exact655 _ _ _).mp y
      exact ⟨stat,List.isEmpty_iff.mp clear,(bound_row_exact655 _ _ _).mp x,out.1,out.2⟩
    · rename_i bad
      cases Option.some.inj rest
      exact ⟨stat,fun h => bad (List.isEmpty_iff.mpr h)⟩
  · cases p with
    | staticRejected st =>
      rintro ⟨stWritten,bad⟩
      simp [runUpperBranch655,(upper_static_exact655 _ _ _ _).mpr stWritten,bad,List.isEmpty_iff]
    | checked st row member =>
      rintro ⟨stWritten,clear,rowWritten,chosen,bytes⟩
      simp [runUpperBranch655,(upper_static_exact655 _ _ _ _).mpr stWritten,clear,
        (bound_row_exact655 _ _ _).mpr rowWritten,(located_choice_exact655 _ _ _).mpr ⟨chosen,bytes⟩]

structure Frontier655 where
  entry : ReadEntry
  block : Block
  parts : CallParts655

def readFrontier655 (files : List OriginalFile) (q : OriginalOccurrence) : Option Frontier655 := do
  let e ← readEntry files q.path
  let b ← checkedCallBlock e q
  let p ← parseParts655 b.text
  return ⟨e,b,p⟩

def FrontierWritten655 (files : List OriginalFile) (q : OriginalOccurrence) (f : Frontier655) : Prop :=
  EntryReadWritten files q.path f.entry ∧ CallWritten f.entry q f.block ∧
  PartsWritten655 f.block.text f.parts

theorem frontier_exact655 (files : List OriginalFile) (q : OriginalOccurrence) (f : Frontier655) :
    readFrontier655 files q = some f ↔ FrontierWritten655 files q f := by
  constructor
  · intro rd
    simp only [readFrontier655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨e,ee,b,bb,p,pp,eq⟩ := rd
    cases Option.some.inj eq
    exact ⟨(direct_entry_exact _ _ _).mp ee,(call_block_exact _ _ _).mp bb,(parse_parts_exact655 _ _).mp pp⟩
  · rintro ⟨e,b,p⟩
    have el := (direct_entry_exact _ _ _).mpr e
    have bl := (call_block_exact _ _ _).mpr b
    have pl := (parse_parts_exact655 _ _).mpr p
    cases f
    simp [readFrontier655,el,bl,pl]

inductive Priority655 where
  | upper (u : UpperAnswer655)
  | role (r : OriginalObservation654)
  deriving DecidableEq, Repr

/-- This fronts rather than modifies C654's role stage. No role search
is run on an admitted upper envelope, including a collision. An upper
envelope not supported here has no answer, not a fabricated role miss. -/
def runPriority655 (files : List OriginalFile) (q : OriginalOccurrence) : Option Priority655 := do
  let front ← readFrontier655 files q
  if upperEnvelopeMarker front.parts.receiver then
    (runUpperBranch655 files front.entry q).map .upper
  else (observeOriginal files q).map .role

def PriorityWritten655 (files : List OriginalFile) (q : OriginalOccurrence) (out : Priority655) : Prop :=
  ∃ f, FrontierWritten655 files q f ∧
    match out with
    | .upper u => upperEnvelopeMarker f.parts.receiver = true ∧ UpperAnswerWritten655 files f.entry q u
    | .role r => upperEnvelopeMarker f.parts.receiver = false ∧ OriginalObservationWritten files q r

theorem priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence) (out : Priority655) :
    runPriority655 files q = some out ↔ PriorityWritten655 files q out := by
  constructor
  · intro rd
    unfold runPriority655 at rd
    obtain ⟨f,fr,rest⟩ := Option.bind_eq_some_iff.mp rd
    have wf := (frontier_exact655 _ _ _).mp fr
    cases h : upperEnvelopeMarker f.parts.receiver with
    | false =>
      simp only [h,Bool.false_eq_true,ite_false] at rest
      obtain ⟨r,rr,eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      exact ⟨f,wf,h,(observe_original_exact _ _ _).mp rr⟩
    | true =>
      simp only [h,ite_true] at rest
      obtain ⟨u,ur,eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      exact ⟨f,wf,h,(upper_branch_exact655 _ _ _ _).mp ur⟩
  · rintro ⟨f,wf,rest⟩
    have fr := (frontier_exact655 _ _ _).mpr wf
    cases out with
    | upper u =>
      obtain ⟨h,answer⟩ := rest
      simp [runPriority655,fr,h,(upper_branch_exact655 _ _ _ _).mpr answer]
    | role r =>
      obtain ⟨h,answer⟩ := rest
      simp [runPriority655,fr,h,(observe_original_exact _ _ _).mpr answer]

theorem written_upper_never_role655 {files : List OriginalFile} {q : OriginalOccurrence}
    {front : Frontier655} (wf : FrontierWritten655 files q front)
    (upper : upperEnvelopeMarker front.parts.receiver = true) (r : OriginalObservation654) :
    ¬ PriorityWritten655 files q (.role r) := by
  rintro ⟨other,wo,rest⟩
  have f := (frontier_exact655 _ _ _).mpr wf
  have g := (frontier_exact655 _ _ _).mpr wo
  cases Option.some.inj (g.symm.trans f)
  exact Bool.false_ne_true (rest.1.symm.trans upper)

def checkPriority655 (files : List OriginalFile) (q : OriginalOccurrence) (out : Priority655) : Bool :=
  decide (runPriority655 files q = some out)

theorem checked_priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence) (out : Priority655) :
    checkPriority655 files q out = true ↔ PriorityWritten655 files q out := by
  simp only [checkPriority655,decide_eq_true_eq,priority_exact655]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
