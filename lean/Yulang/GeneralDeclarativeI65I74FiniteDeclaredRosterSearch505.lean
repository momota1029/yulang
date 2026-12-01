import Yulang.GeneralDeclarativeI65I74FixedDeclaredRosterMatch505

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Origin ModeWindow)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Raw task only after checking the old indexed authored comparison.
Keeping the task data separate lets the search remain executable. -/
def nativeFixedTaskAtIndices505 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) (i j : Nat) : Option FixedNativeTask505 :=
  if checkG06ModeWindow499 s a p i j then
    (readG06NativeSourcePair499 s a p i j).map fun (lo,hi) =>
      ⟨false,normalize p,lo.endpoint,hi.endpoint⟩
  else none

def nativeFixedTasksForOriginalArgument505 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) : List FixedNativeTask505 :=
  let idx := List.range s.origins.length
  idx.flatMap fun i => idx.filterMap fun j => nativeFixedTaskAtIndices505 s a p i j

private theorem actual_native_pair_indices_are_in_original_range505
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern} {i j : Nat} {lo hi : Origin}
    (h : readG06NativeSourcePair499 s a p i j = some (lo,hi)) :
    i<s.origins.length ∧ j<s.origins.length := by
  unfold readG06NativeSourcePair499 at h
  change (s.origins[i]?.bind fun l => s.origins[j]?.bind fun u =>
    if checkG06NativeEndpoints499 a s p l u then some (l,u) else none) = some (lo,hi) at h
  obtain ⟨_,atI,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,atJ,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨(List.getElem?_eq_some_iff.mp atI).1,(List.getElem?_eq_some_iff.mp atJ).1⟩

theorem original_argument_task_catalogue_is_exact_for_real_mode_windows505
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) (t : FixedNativeTask505) :
    t ∈ nativeFixedTasksForOriginalArgument505 s a p ↔
      ∃ w : ModeWindow s a p, t = (⟨a,p,w⟩ : FixedAuthoredNativeTask505 s).toTask := by
  simp only [nativeFixedTasksForOriginalArgument505,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨i,_,j,_,selected⟩
    by_cases accept : checkG06ModeWindow499 s a p i j = true
    · obtain ⟨w,read⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 s a p i j accept
      refine ⟨w,?_⟩
      have same : (⟨a,p,w⟩ : FixedAuthoredNativeTask505 s).toTask = t := by
        simpa [nativeFixedTaskAtIndices505,accept,read,FixedAuthoredNativeTask505.toTask] using selected
      exact same.symm
    · simp [nativeFixedTaskAtIndices505,accept] at selected
  · rintro ⟨w,rfl⟩
    obtain ⟨i,j,read,passed⟩ := every_original_g06_mode_window_has_exact_indexed_replay499 w
    have range := actual_native_pair_indices_are_in_original_range505 read
    exact ⟨i,range.1,j,range.2,by simp [nativeFixedTaskAtIndices505,passed,read,FixedAuthoredNativeTask505.toTask]⟩

/-- Search only the authored window alternatives of the fixed ordered
original arguments. No global capture-table product is added. -/
def searchFixedOriginalDeclaredWindows505 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List FixedNativeTask505 → Bool
  | [],[],before => checkFixedNativeBundle505 s before.reverse
  | a::as,p::ps,before =>
    (nativeFixedTasksForOriginalArgument505 s a p).any fun t =>
      searchFixedOriginalDeclaredWindows505 s as ps (t::before)
  | _,_,_ => false

private theorem exact_authored_task_of_a_fixed_original_request505 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) (r : FixedAuthoredNativeTask505 s)
    (aEq : r.original=a) (pEq : r.written=p) :
    r.toTask ∈ nativeFixedTasksForOriginalArgument505 s a p := by
  cases r with
  | mk left written w =>
    change left=a at aEq
    change written=p at pEq
    subst left; subst written
    exact (original_argument_task_catalogue_is_exact_for_real_mode_windows505 ..).mpr ⟨w,rfl⟩

theorem window_alternative_search_is_exact_for_every_fixed_prior_task_prefix505
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (prior : List FixedNativeTask505) :
    searchFixedOriginalDeclaredWindows505 s as ps prior = true ↔
      ∃ windows : List (FixedAuthoredNativeTask505 s),
        windows.map FixedAuthoredNativeTask505.original = as ∧
        windows.map FixedAuthoredNativeTask505.written = ps ∧
        checkFixedNativeBundle505 s (prior.reverse ++ windows.map FixedAuthoredNativeTask505.toTask) = true := by
  induction as generalizing ps prior with
  | nil =>
    cases ps with
    | nil =>
      constructor
      · intro ok
        exact ⟨[],rfl,rfl,by simpa [searchFixedOriginalDeclaredWindows505] using ok⟩
      · rintro ⟨xs,ordered,_,yes⟩
        have noEntries : xs=[] := List.map_eq_nil_iff.mp ordered
        subst xs
        simpa [searchFixedOriginalDeclaredWindows505] using yes
    | cons p ps =>
      constructor
      · intro bad; cases bad
      · rintro ⟨xs,ordered,pat,_⟩
        have noEntries : xs=[] := List.map_eq_nil_iff.mp ordered
        subst xs
        cases pat
  | cons a rest ih =>
    cases ps with
    | nil =>
      constructor
      · intro bad; cases bad
      · rintro ⟨xs,args,pat,_⟩
        have noEntries : xs=[] := List.map_eq_nil_iff.mp pat
        subst xs
        cases args
    | cons p ps =>
      simp only [searchFixedOriginalDeclaredWindows505,List.any_eq_true]
      constructor
      · rintro ⟨t,listed,ok⟩
        obtain ⟨w,tEq⟩ := (original_argument_task_catalogue_is_exact_for_real_mode_windows505 ..).mp listed
        obtain ⟨more,hargs,hpatterns,checked⟩ := (ih ps (t::prior)).mp ok
        refine ⟨⟨a,p,w⟩::more, by simp [hargs],by simp [hpatterns],?_⟩
        simpa [tEq,List.reverse_cons,List.append_assoc] using checked
      · rintro ⟨xs,args,patterns,yes⟩
        cases xs with
        | nil => cases args
        | cons r rs =>
          obtain ⟨aEq,asEq⟩ := List.cons.inj args
          obtain ⟨pEq,psEq⟩ := List.cons.inj patterns
          refine ⟨r.toTask,exact_authored_task_of_a_fixed_original_request505 s a p r aEq pEq,
            (ih ps (r.toTask::prior)).mpr ⟨rs,asEq,psEq,?_⟩⟩
          simpa [List.reverse_cons,List.append_assoc] using yes

def checkOriginalAllDeclaredCandidate505 (p : FullProblem) (i ord : Nat) (d : Declaration) : Bool :=
  decide (rosterCell485 p i=some (ord,d)) &&
    searchFixedOriginalDeclaredWindows505 p.old.state.core p.old.root.demand.arguments d.head []

/-- Exact existence over original all-declared plans only. A failure does
not exclude ordinary/mixed head paths or choose a language verdict. -/
theorem original_all_declared_candidate_search_is_exact_for_its_fixed_source_scope505
    (p : FullProblem) (i ord : Nat) (d : Declaration) :
    checkOriginalAllDeclaredCandidate505 p i ord d = true ↔
      ∃ plan : FixedDeclaredRoster505 p i ord d, checkFixedDeclaredRoster505 plan = true := by
  simp only [checkOriginalAllDeclaredCandidate505,Bool.and_eq_true_iff,decide_eq_true_eq,
    roster_cell_reads_exactly_its_two_original_slots485,
    window_alternative_search_is_exact_for_every_fixed_prior_task_prefix505,List.reverse_nil,List.nil_append]
  constructor
  · rintro ⟨original,windows,args,pats,yes⟩
    exact ⟨⟨original,windows,args,pats⟩,yes⟩
  · rintro ⟨plan,yes⟩
    exact ⟨plan.roster,plan.windows,plan.argumentOrder,plan.writtenOrder,yes⟩

theorem accepting_original_all_declared_search_produces_actual_g05_positive_evidence505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (yes : checkOriginalAllDeclaredCandidate505 p i ord d = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    LocalVerdict502 s i ord d .rigidMatch ∧ LocalModelEvidence502 s m i ord d .rigidMatch := by
  obtain ⟨plan,accepted⟩ := (original_all_declared_candidate_search_is_exact_for_its_fixed_source_scope505 ..).mp yes
  exact ⟨a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505 s plan accepted,
    a_verified_fixed_declared_roster_has_the_actual_g05_model_evidence505 s plan accepted m fit⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
