import Yulang.GeneralDeclarativeI65I74SurfaceA2I134AliasWindows655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

private theorem pairedMember655 {A B : Type} {F : A → B → Prop} {xs : List A} {ys : List B}
    (all : Corresponds F xs ys) {y : B} (mem : y ∈ ys) : ∃ x ∈ xs, F x y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Corresponds] at *
  | cons x rest ih =>
    cases ys with
    | nil => simp at mem
    | cons y' ys =>
      rcases List.mem_cons.mp mem with eq | m
      · subst y'
        exact ⟨x,List.mem_cons_self,all.1⟩
      · obtain ⟨a,b,c⟩ := ih all.2 m
        exact ⟨a,List.mem_cons_of_mem _ b,c⟩

theorem selected_delay_original_pair655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : MixedElection655} {r : SelectedDelay655}
    (scope : MixedElectionWritten655 files q p) (selected : SelectedDelayWritten655 files p r) :
    ∃ s : OriginalFile × Block, ∃ rs,
      OriginalWhereWritten s.1 s.2 r.selected.head r.selected.clauses ∧
      DemandPairWritten655 files rs r.selected.head r.selected.clauses r.plan := by
  obtain ⟨h,_,one,plan,_⟩ := selected
  have loc : r.selected ∈ selectedMixedCandidates655 p.inputs h := by rw [one]; exact List.mem_cons_self
  have raw : r.selected ∈ p.inputs.rows := (List.mem_filter.mp loc).1
  obtain ⟨_,_,_,_,e,rs,_,_,roster,_⟩ := scope.2.2.1
  obtain ⟨m,_,row⟩ := pairedMember655 roster raw
  obtain ⟨s,_,found,_,_,_,eligible,_⟩ := row
  rw [plan] at eligible
  exact ⟨s,rs,found,eligible⟩

theorem alias_endpoints_ordered655 {files : List OriginalFile} {rs : List Role2}
    {s : OriginalFile × Block} {h : HeadRead} {ws : List WhereAt} {p : DemandPair655}
    (lines : OriginalWhereWritten s.1 s.2 h ws)
    (auth : DemandPairWritten655 files rs h ws p) :
    (aliasOutput655 p).path = (aliasInput655 p).path ∧
    (aliasOutput655 p).hi < (aliasInput655 p).lo ∧
    (p.seed = none → (aliasSelf655 p).hi < (aliasOutput655 p).lo) := by
  obtain ⟨f,_,_,fullBound,raw⟩ := auth.2.2.1
  have emit := provider_alias_render655 p auth.2.1
  have size := congrArg ByteArray.size raw
  rw [ByteArray.size_extract,Nat.min_eq_left fullBound] at size
  change p.provider.span.hi - p.provider.span.lo = p.provider.clause.emit.utf8ByteSize at size
  have len := congrArg String.utf8ByteSize emit
  simp only [String.utf8ByteSize_append] at len
  rw [auth.1] at lines
  obtain ⟨paths,order⟩ := original_pair_where_order655 lines
  refine ⟨paths,?_,?_⟩
  · simp only [aliasOutput655,aliasInput655,afterPrefix655]
    omega
  · intro self
    have wider : (providerPrefix655 p).utf8ByteSize =
        (providerInputPrefix655 p).utf8ByteSize + (aliasText655 p).utf8ByteSize +
        (", " ++ p.provideSlot ++ " = ").utf8ByteSize := by
      simp only [providerPrefix655,providerInputPrefix655,self,String.utf8ByteSize_append]
      omega
    have positive : 0 < (", " ++ p.provideSlot ++ " = ").utf8ByteSize := by
      simp only [String.utf8ByteSize_append]
      have two : ", ".utf8ByteSize = 2 := rfl
      omega
    simp only [aliasSelf655,aliasOutput655,afterPrefix655]
    omega

structure AliasObserver655 where
  output : FileSite
  input : FileSite
  selfInput : Option FileSite
  deriving DecidableEq, Repr

def aliasTape655 (p : DemandPair655) : AliasObserver655 :=
  ⟨aliasOutput655 p,aliasInput655 p,if p.seed.isNone then some (aliasSelf655 p) else none⟩

def readAliasObserver655 (files : List OriginalFile) (q : OriginalOccurrence) (view : FinalView655) :
    Option AliasObserver655 := do
  if !checkFinalView655 files q view then none else
    let .delayed r := view.ruling | none
    let d ← r.delayed
    return aliasTape655 d.plan

def AliasObserverWritten655 (files : List OriginalFile) (q : OriginalOccurrence) (view : FinalView655)
    (a : AliasObserver655) : Prop :=
  FinalViewWritten655 files q view ∧
  ∃ r d, view.ruling = .delayed r ∧ r.delayed = some d ∧ a = aliasTape655 d.plan ∧
      WindowInOriginal files (aliasText655 d.plan).toUTF8 a.output ∧
      WindowInOriginal files (aliasText655 d.plan).toUTF8 a.input ∧
      a.output.path = a.input.path ∧ a.output.hi < a.input.lo ∧
      ∀ s, a.selfInput = some s →
        WindowInOriginal files (aliasText655 d.plan).toUTF8 s ∧ s.hi < a.output.lo

theorem alias_observer_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (a : AliasObserver655) :
    readAliasObserver655 files q view = some a ↔ AliasObserverWritten655 files q view a := by
  constructor
  · intro h
    unfold readAliasObserver655 at h
    split at h
    · contradiction
    · rename_i noReject
      have okay : checkFinalView655 files q view = true := by
        cases check : checkFinalView655 files q view <;> simp_all
      have written := (checked_final_view_exact655 _ _ _).mp okay
      split at h
      · rename_i r vr
        obtain ⟨d,dp,here⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj here
        have stitched := written.1
        rw [vr] at stitched
        have role : MixedRoleWritten655 files q r := stitched.2.2
        have delay := role.2
        rw [dp] at delay
        obtain ⟨s,rs,whereOrig,pair⟩ := selected_delay_original_pair655 role.1 delay
        obtain ⟨output,input,self⟩ := alias_physical_windows655 pair
        obtain ⟨same,order,selfOrder⟩ := alias_endpoints_ordered655 whereOrig pair
        refine ⟨written,r,d,vr,dp,rfl,output,input,same,order,?_⟩
        intro site origin
        cases n : d.plan.seed with
        | none =>
          have e : aliasSelf655 d.plan = site := by simpa [aliasTape655,n] using origin
          exact ⟨e ▸ self n,e ▸ selfOrder n⟩
        | some seed => simp [aliasTape655,n] at origin
      · contradiction
  · rintro ⟨viewWritten,r,d,vr,dr,eq,_,_,_,_,_⟩
    have bound := (checked_final_view_exact655 _ _ _).mpr viewWritten
    simp [readAliasObserver655,bound,vr,dr,eq]

def checkAliasObserver655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (a : AliasObserver655) : Bool :=
  decide (readAliasObserver655 files q view = some a)

theorem checked_alias_observer_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (a : AliasObserver655) :
    checkAliasObserver655 files q view a = true ↔ AliasObserverWritten655 files q view a := by
  simp only [checkAliasObserver655,decide_eq_true_eq,alias_observer_exact655]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
