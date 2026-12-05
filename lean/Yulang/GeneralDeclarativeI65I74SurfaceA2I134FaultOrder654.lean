import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Dictionary654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

/-- Ordered exact occurrence list, not just membership up to permutation.
Separate duplicate written methods may have separate original sites. -/
inductive ExcessNamesWritten (i : ImplMethods) (r : RoleMethods) :
    List NameWindow → List MethodFault → Prop where
  | nil : ExcessNamesWritten i r [] []
  | keep {x xs ds} : x.name ≠ r.signature.name → ExcessNamesWritten i r xs ds →
      ExcessNamesWritten i r (x::xs) (unexpectedMethod i r x :: ds)
  | skip {x xs ds} : x.name = r.signature.name → ExcessNamesWritten i r xs ds →
      ExcessNamesWritten i r (x::xs) ds

def excessNames (i : ImplMethods) (r : RoleMethods) (xs : List NameWindow) : List MethodFault :=
  (xs.filter (fun m => m.name != r.signature.name)).map (unexpectedMethod i r)

theorem excess_names_exact (i : ImplMethods) (r : RoleMethods) (xs : List NameWindow)
    (out : List MethodFault) : excessNames i r xs = out ↔ ExcessNamesWritten i r xs out := by
  constructor
  · intro same
    subst out
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      by_cases good : x.name = r.signature.name
      · have eq : excessNames i r (x::xs) = excessNames i r xs := by simp [excessNames,good]
        exact eq.symm ▸ .skip good ih
      · have eq : excessNames i r (x::xs) = unexpectedMethod i r x :: excessNames i r xs := by
          simp [excessNames,good]
        exact eq.symm ▸ .keep good ih
  · intro written
    induction written with
    | nil => rfl
    | keep notEq _ ih => simp [excessNames,notEq,← ih]
    | skip eq _ ih => simp [excessNames,eq,← ih]

def HasRequiredMethod (i : ImplMethods) (r : RoleMethods) : Prop :=
  r.defaulted = true ∨ ∃ m ∈ i.own, m.name = r.signature.name

def OrderedOneFaultList (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) : Prop :=
  (HasRequiredMethod i r ∧ ExcessNamesWritten i r i.own ds) ∨
    (¬ HasRequiredMethod i r ∧ ∃ extra, ExcessNamesWritten i r i.own extra ∧
      ds = missingMethod i r :: extra)

def calcOneFaultList (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  (if r.defaulted || i.own.any (fun m => m.name == r.signature.name) then [] else [missingMethod i r]) ++
    excessNames i r i.own

theorem calc_one_fault_exact (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) :
    calcOneFaultList i r = ds ↔ OrderedOneFaultList i r ds := by
  have ok :
      (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = true ↔
      HasRequiredMethod i r := by
    simp [HasRequiredMethod,Bool.or_eq_true,List.any_eq_true]
  unfold calcOneFaultList OrderedOneFaultList
  split
  · rename_i observed
    have support := ok.mp observed
    simp [support,← excess_names_exact]
  · rename_i absent
    have missing : ¬ HasRequiredMethod i r := fun h => absent (ok.mpr h)
    simp [missing,← excess_names_exact,eq_comm]

def roleForMethods (s : LoadedMethods) (i : ImplMethods) : Option RoleMethods :=
  match s.roles.filter (fun r => r.role.name == i.role.name) with
  | [r] => if i.arity == r.arity then some r else none
  | _ => none

theorem role_for_methods_exact (s : LoadedMethods) (i : ImplMethods) (r : RoleMethods) :
    roleForMethods s i = some r ↔ DeclaredRole s i r := by
  have same : roleForMethods s i =
      (unique (s.roles.filter (fun x => x.role.name == i.role.name))).bind
        (fun x => if i.arity == x.arity then some x else none) := by
    unfold roleForMethods unique
    cases (s.roles.filter (fun x => x.role.name == i.role.name)) with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  rw [same]
  change ((unique (s.roles.filter (fun x => x.role.name == i.role.name))).bind
      (fun x => if i.arity == x.arity then some x else none)) = some r ↔
    (s.roles.filter (fun x => x.role.name == i.role.name)) = [r] ∧ i.arity = r.arity
  constructor
  · intro rd
    obtain ⟨x,selected,claim⟩ := Option.bind_eq_some_iff.mp rd
    split at claim
    · rename_i ar
      cases Option.some.inj claim
      exact ⟨(unique_exact _ _).mp selected,beq_iff_eq.mp ar⟩
    · contradiction
  · rintro ⟨one,arity⟩
    simp [(unique_exact _ _).mpr one,arity]

/-- The independent static error roster keeps original occurrence order.
The old C650 report and this row-capable scan share only the static
inventory and the staged missing/unexpected operation. -/
def OrderedMethodFaults (s : LoadedMethods) (out : List MethodFault) : Prop :=
  ∃ groups, Corresponds
    (fun i ds => ∃ r, DeclaredRole s i r ∧ OrderedOneFaultList i r ds)
    s.impls groups ∧ groups.flatten = out

def nextFaultGroup (s : LoadedMethods) (i : ImplMethods) : Option (List MethodFault) :=
  (roleForMethods s i).map (calcOneFaultList i)

theorem next_fault_group_exact (s : LoadedMethods) (i : ImplMethods) (ds : List MethodFault) :
    nextFaultGroup s i = some ds ↔ ∃ r, DeclaredRole s i r ∧ OrderedOneFaultList i r ds := by
  simp [nextFaultGroup,Option.map_eq_some_iff,role_for_methods_exact,calc_one_fault_exact]

theorem ordered_method_faults_exact (s : LoadedMethods) (ds : List MethodFault) :
    methodFaults s = some ds ↔ OrderedMethodFaults s ds := by
  change (((s.impls.mapM (nextFaultGroup s)).bind fun groups => some groups.flatten) = some ds) ↔ _
  simp only [Option.bind_eq_some_iff,Option.some.injEq,OrderedMethodFaults]
  exact exists_congr fun _ => and_congr_left' (map_read_exact _ _ (next_fault_group_exact s) _ _)

def OriginalOrderedStaticWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) : Prop :=
  StaticInputsWritten files q p ∧ OrderedMethodFaults p.methods p.faults

theorem original_ordered_static_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) :
    readOriginalStatic files q = some p ↔ OriginalOrderedStaticWritten files q p := by
  constructor
  · intro st
    have independent := (original_static_sound _ _ _ st).1
    unfold readOriginalStatic at st
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at st
    obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := st
    split at rest
    · obtain ⟨_,rd,which⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj which
      exact ⟨independent,(ordered_method_faults_exact _ _).mp rd⟩
    · contradiction
  · rintro ⟨⟨e,b,ent,call,c,span,roster,windows⟩,faults⟩
    have ds := (ordered_method_faults_exact _ _).mpr faults
    have tokens := List.all_eq_true.mpr (fun n hn => (checks_name_exact _ _).mpr (windows n hn))
    simp [readOriginalStatic,(direct_entry_exact _ _ _).mpr ent,(call_block_exact _ _ _).mpr call,
      c,(original_methods_exact _ _).mpr roster,ds]
    exact ⟨List.all_eq_true.mp tokens,by cases p; simp_all⟩

def CombinedBoundaryWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (r : Combined654) : Prop :=
  match r.report with
  | .staticRejected p => OriginalOrderedStaticWritten files q p ∧ p.faults ≠ [] ∧ r.dictionary = none
  | .elected p => TypedElectionWritten files q p ∧ DictResultWritten files q p r.dictionary

theorem combined_boundary_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (r : Combined654) : runCombined files q = some r ↔ CombinedBoundaryWritten files q r := by
  cases r with
  | mk report dict =>
    cases report with
    | elected p => exact combined_elected_exact _ _ _ _
    | staticRejected p =>
      constructor
      · intro go
        obtain ⟨rfl,_,nonempty⟩ := combined_diagnostic_never_materializes _ _ _ _ go
        change OriginalOrderedStaticWritten files q p ∧ p.faults ≠ [] ∧ none = none
        unfold runCombined at go
        obtain ⟨r,res,same⟩ := Option.bind_eq_some_iff.mp go
        cases r with
        | elected s =>
          have eq : ScopeResult654.elected s = .staticRejected p :=
            congrArg Combined654.report (Option.some.inj same)
          cases eq
        | staticRejected s =>
          have eq := ScopeResult654.staticRejected.inj (congrArg Combined654.report (Option.some.inj same))
          subst s
          have rd : readOriginalStatic files q = some p := by
            unfold runScopedWhere at res
            obtain ⟨st,read,res⟩ := Option.bind_eq_some_iff.mp res
            split at res
            · have none : False := by
                simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at res
                obtain ⟨_,_,_,_,last⟩ := res
                split at last
                · cases Option.some.inj last
                · contradiction
              exact none.elim
            · have same' := ScopeResult654.staticRejected.inj (Option.some.inj res)
              simpa [same'] using read
          exact ⟨(original_ordered_static_exact _ _ _).mp rd,nonempty,rfl⟩
      · rintro ⟨src,nonempty,rfl⟩
        have read := (original_ordered_static_exact _ _ _).mpr src
        have outer : runScopedWhere files q = some (.staticRejected p) := by
          simp [runScopedWhere,read,nonempty]
        simp [runCombined,outer]

theorem check_combined_boundary_exact (files : List OriginalFile) (q : OriginalOccurrence) (r : Combined654) :
    checkCombined files q r = true ↔ CombinedBoundaryWritten files q r := by
  simp only [checkCombined,decide_eq_true_eq,combined_boundary_exact]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
