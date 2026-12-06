import UnchangedNormal671

namespace Dots.I137.C672.Ordered
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def needs (i : ImplMethods) (r : RoleMethods) : Prop :=
  r.defaulted = false ∧ ∀ m ∈ i.own, m.name ≠ r.signature.name

inductive ExpectedMissing (i : ImplMethods) (r : RoleMethods) : List MethodFault → Prop
  | present : needs i r → ExpectedMissing i r [missingMethod i r]
  | absent : ¬ needs i r → ExpectedMissing i r []

inductive ExpectedExtra (i : ImplMethods) (r : RoleMethods) : List NameWindow → List MethodFault → Prop
  | nil : ExpectedExtra i r [] []
  | keep {m ms ds} : m.name ≠ r.signature.name → ExpectedExtra i r ms ds →
      ExpectedExtra i r (m::ms) (unexpectedMethod i r m :: ds)
  | skip {m ms ds} : m.name = r.signature.name → ExpectedExtra i r ms ds →
      ExpectedExtra i r (m::ms) ds

inductive OrderedRoster (s : LoadedMethods) : List ImplMethods → List MethodFault → Prop
  | nil : OrderedRoster s [] []
  | cons {i is r missing extra tail} : DeclaredRole s i r →
      ExpectedMissing i r missing → ExpectedExtra i r i.own extra → OrderedRoster s is tail →
      OrderedRoster s (i::is) ((missing ++ extra) ++ tail)

def useRole (s : LoadedMethods) (i : ImplMethods) : Option RoleMethods :=
  match s.roles.filter (fun r => r.role.name == i.role.name) with
  | [r] => if i.arity == r.arity then some r else none
  | _ => none

def prefixFaults (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  if r.defaulted || i.own.any (fun m => m.name == r.signature.name) then [] else [missingMethod i r]

def extras (i : ImplMethods) (r : RoleMethods) (names : List NameWindow) : List MethodFault :=
  (names.filter (fun m => m.name != r.signature.name)).map (unexpectedMethod i r)

def packetFrom (s : LoadedMethods) (is : List ImplMethods) : Option (List MethodFault) := do
  let groups ← is.mapM fun i => (useRole s i).map (fun r => prefixFaults i r ++ extras i r i.own)
  return groups.flatten

theorem exact_archived_function (s : LoadedMethods) : methodFaults s = packetFrom s s.impls := rfl

theorem use_role_exact (s : LoadedMethods) (i : ImplMethods) (r : RoleMethods) :
    useRole s i = some r ↔ DeclaredRole s i r := by
  unfold useRole DeclaredRole
  change (match s.roles.filter (fun r => r.role.name == i.role.name) with
    | [r] => if i.arity == r.arity then some r else none
    | _ => none) = some r ↔
      s.roles.filter (fun r => r.role.name == i.role.name) = [r] ∧ i.arity = r.arity
  cases s.roles.filter (fun r => r.role.name == i.role.name) with
  | nil => simp
  | cons a as =>
    cases as with
    | nil =>
      by_cases h : a = r
      · subst r
        by_cases k : i.arity = a.arity <;> simp [k]
      · by_cases k : i.arity = a.arity <;> simp [h,k]
    | cons b bs => simp

theorem is_a_missing_case (i : ImplMethods) (r : RoleMethods) :
    (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = false ↔ needs i r := by
  constructor
  · intro h
    obtain ⟨no,found⟩ := Bool.or_eq_false_iff.mp h
    refine ⟨no,?_⟩
    intro m mem eq
    have yes : i.own.any (fun m => m.name == r.signature.name) = true :=
      List.any_eq_true.mpr ⟨m,mem,beq_iff_eq.mpr eq⟩
    rw [found] at yes
    contradiction
  · rintro ⟨no,missing⟩
    refine Bool.or_eq_false_iff.mpr ⟨no,?_⟩
    cases x : i.own.any (fun m => m.name == r.signature.name) with
    | false => rfl
    | true =>
      obtain ⟨m,mem,eq⟩ := List.any_eq_true.mp x
      exact False.elim (missing m mem (beq_iff_eq.mp eq))

theorem prefix_exact (i : ImplMethods) (r : RoleMethods) (xs : List MethodFault) :
    prefixFaults i r = xs ↔ ExpectedMissing i r xs := by
  unfold prefixFaults
  cases e : r.defaulted || i.own.any (fun m => m.name == r.signature.name) with
  | false =>
    have k := (is_a_missing_case i r).mp e
    constructor
    · intro h
      simp only [Bool.false_eq_true,ite_false] at h
      subst xs
      exact .present k
    · intro h
      cases h with
      | present _ => rfl
      | absent no => exact False.elim (no k)
  | true =>
    have k : ¬ needs i r := by
      intro yes
      have no := (is_a_missing_case i r).mpr yes
      rw [e] at no
      contradiction
    constructor
    · intro h
      simp only [ite_true] at h
      subst xs
      exact .absent k
    · intro h
      cases h with
      | present yes => exact False.elim (k yes)
      | absent _ => rfl

theorem extra_exact (i : ImplMethods) (r : RoleMethods) (ms : List NameWindow)
    (fs : List MethodFault) : extras i r ms = fs ↔ ExpectedExtra i r ms fs := by
  constructor
  · induction ms generalizing fs with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons m ms ih =>
      intro e
      by_cases same : m.name = r.signature.name
      · exact .skip same (ih _ (by simpa [extras,same] using e))
      · have eq : unexpectedMethod i r m :: extras i r ms = fs := by simpa [extras,same] using e
        cases eq
        exact .keep same (ih _ rfl)
  · intro h
    induction h with
    | nil => rfl
    | keep no rest ih => simp [extras,no] at ih ⊢; exact ih
    | skip yes rest ih => simpa [extras,yes] using ih

theorem whole_packet_exact (s : LoadedMethods) (is : List ImplMethods) (fs : List MethodFault) :
    packetFrom s is = some fs ↔ OrderedRoster s is fs := by
  constructor
  · induction is generalizing fs with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons i is ih =>
      intro run
      unfold packetFrom at run
      obtain ⟨gs,groups,final⟩ := Option.bind_eq_some_iff.mp run
      rw [List.mapM_cons] at groups
      obtain ⟨g,head,rest⟩ := Option.bind_eq_some_iff.mp groups
      obtain ⟨r,role,eq⟩ := Option.map_eq_some_iff.mp head
      obtain ⟨tail,packed,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      cases eq
      cases final
      exact .cons ((use_role_exact _ _ _).mp role) ((prefix_exact _ _ _).mp rfl)
        ((extra_exact _ _ _ _).mp rfl) (ih _ (by simp [packetFrom,packed]))
  · intro h
    induction h with
    | nil => rfl
    | @cons i is r m e tail chosen missing extra rem ih =>
      obtain ⟨groups,runs,result⟩ := Option.bind_eq_some_iff.mp ih
      have flat := Option.some.inj result
      unfold packetFrom
      simp only [List.mapM_cons,Option.bind_eq_bind,(use_role_exact _ _ _).mpr chosen,Option.map_some,
        (prefix_exact _ _ _).mpr missing,(extra_exact _ _ _ _).mpr extra,runs,Option.bind_some]
      change some ((m ++ e) ++ groups.flatten) = some ((m ++ e) ++ tail)
      rw [flat]

theorem exact_frozen_packet_order (s : LoadedMethods) (fs : List MethodFault) :
    methodFaults s = some fs ↔ OrderedRoster s s.impls fs := by
  rw [exact_archived_function,whole_packet_exact]

def OrderedStaticSource (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) : Prop :=
  ∃ p s, StaticWritten files q p s ∧ OrderedRoster s s.impls ds

theorem ordered_static_source_iff_complete_archived_scanner_output
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault) :
    readMethodFaults files q = some ds ↔ OrderedStaticSource files q ds := by
  constructor
  · intro h
    unfold readMethodFaults at h
    obtain ⟨p,hp,k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,k⟩ := Option.bind_eq_some_iff.mp k
    by_cases yes : s.tokens.all (checksName files) = true
    · simp only [yes,ite_true] at k
      have facts := (faults_sound_complete s ds k).1
      have windows : LoadedTokenWindowsWritten files s :=
        fun n hn => (checks_name_exact files n).mp ((List.all_eq_true.mp yes) n hn)
      exact ⟨p,s,⟨(lexical_pack_exact _ _ _).mp hp,
        (read_loaded_methods_exact _ _).mp hs,windows,facts⟩,(exact_frozen_packet_order _ _).mp k⟩
    · simp [yes] at k
  · rintro ⟨p,s,⟨pack,roster,windows,_⟩,ordered⟩
    have h : s.tokens.all (checksName files) = true :=
      List.all_eq_true.mpr fun n hn => (checks_name_exact files n).mpr (windows n hn)
    simp only [readMethodFaults,Option.bind_eq_bind,(lexical_pack_exact _ _ _).mpr pack,
      (read_loaded_methods_exact _ _).mpr roster,Option.bind_some,h,ite_true,(exact_frozen_packet_order _ _).mpr ordered]

theorem same_original_bundle_has_one_ordered_static_result
    (files : List OriginalFile) (q : OriginalOccurrence) (a b : List MethodFault)
    (ha : OrderedStaticSource files q a) (hb : OrderedStaticSource files q b) : a = b :=
  Option.some.inj (((ordered_static_source_iff_complete_archived_scanner_output _ _ _).mpr ha).symm.trans
    ((ordered_static_source_iff_complete_archived_scanner_output _ _ _).mpr hb))

theorem every_member_of_exact_ordered_packet_retains_original_windows
    (files : List OriginalFile) (q : OriginalOccurrence) (a : List MethodFault)
    (original : OrderedStaticSource files q a) :
    ∀ d ∈ a, FaultWindowsWritten files d := by
  obtain ⟨_,s,⟨_,_,win,_⟩,rel⟩ := original
  have old := (faults_sound_complete s a ((exact_frozen_packet_order _ _).mpr rel)).2
  exact fun d mem => fault_windows_from_roster files s d win ((old d).mp mem)

open Dots.I137.C671.FullArchive

theorem exact_unconditionally_ordered_scanner_and_conditional_syntax_gate
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence) (a : MethodFault) (ds : List MethodFault) :
    runWithDiagnosticGuard g files q = some (.staticRejected (a::ds)) ↔
      OrderedStaticSource files q (a::ds) ∧ g files q = true := by
  rw [exact_scanner_and_replacement_gate,ordered_static_source_iff_complete_archived_scanner_output]

#print axioms exact_archived_function
#print axioms use_role_exact
#print axioms is_a_missing_case
#print axioms prefix_exact
#print axioms extra_exact
#print axioms whole_packet_exact
#print axioms exact_frozen_packet_order
#print axioms ordered_static_source_iff_complete_archived_scanner_output
#print axioms same_original_bundle_has_one_ordered_static_result
#print axioms every_member_of_exact_ordered_packet_retains_original_windows
#print axioms exact_unconditionally_ordered_scanner_and_conditional_syntax_gate
end Dots.I137.C672.Ordered
