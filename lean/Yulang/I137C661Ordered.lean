import Yulang.I137C661Source

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

/-- Per implementation, the missing signature is first if and only if
the role has no default and no written method with that name. -/
def MissingWritten (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) : Prop :=
  (r.defaulted = false ∧ (∀ m ∈ i.own, m.name ≠ r.signature.name) ∧
    ds = [missingMethod i r]) ∨
  ((r.defaulted = true ∨ ∃ m ∈ i.own, m.name = r.signature.name) ∧ ds = [])

/-- Preserve occurrence order, including duplicates if distinct authored
windows happen to describe the same kind of fault. -/
inductive ExtrasWritten (i : ImplMethods) (r : RoleMethods) :
    List NameWindow → List MethodFault → Prop
  | empty : ExtrasWritten i r [] []
  | keep {m ms ds} : m.name = r.signature.name → ExtrasWritten i r ms ds →
      ExtrasWritten i r (m::ms) ds
  | extra {m ms ds} : m.name ≠ r.signature.name → ExtrasWritten i r ms ds →
      ExtrasWritten i r (m::ms) (unexpectedMethod i r m :: ds)

def BatchWritten (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) : Prop :=
  ∃ missing extras, MissingWritten i r missing ∧ ExtrasWritten i r i.own extras ∧
    ds = missing ++ extras

/-- Preserve order across loaded implementation declarations; the bound
role and each batch are source judgments, not inputs to the checker. -/
inductive RowsWritten (s : LoadedMethods) : List ImplMethods → List MethodFault → Prop
  | empty : RowsWritten s [] []
  | row {i is r ds rest} : DeclaredRole s i r → BatchWritten i r ds →
      RowsWritten s is rest → RowsWritten s (i::is) (ds ++ rest)

def OrderedFaultsWritten (s : LoadedMethods) (ds : List MethodFault) : Prop :=
  RowsWritten s s.impls ds

private def missingReader (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  if r.defaulted || i.own.any (fun m => m.name == r.signature.name) then [] else [missingMethod i r]

private def extrasReader (i : ImplMethods) (r : RoleMethods) (ms : List NameWindow) :
    List MethodFault :=
  (ms.filter (fun m => m.name != r.signature.name)).map (unexpectedMethod i r)

private def batchReader (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  missingReader i r ++ extrasReader i r i.own

private def roleReader (s : LoadedMethods) (i : ImplMethods) : Option RoleMethods :=
  match s.roles.filter (fun r => r.role.name == i.role.name) with
  | [r] => if i.arity == r.arity then some r else none
  | _ => none

private theorem role_reader_exact (s : LoadedMethods) (i : ImplMethods) (r : RoleMethods) :
    roleReader s i = some r ↔ DeclaredRole s i r := by
  change roleReader s i = some r ↔
    s.roles.filter (fun x => x.role.name == i.role.name) = [r] ∧ i.arity = r.arity
  unfold roleReader
  cases s.roles.filter (fun x => x.role.name == i.role.name) with
  | nil => simp
  | cons a as =>
    cases as with
    | nil =>
      by_cases h : a = r
      · subst r
        by_cases k : i.arity = a.arity <;> simp [k]
      · by_cases k : i.arity = a.arity <;> simp [h,k]
    | cons b bs => simp

private theorem missing_reader_exact (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) :
    missingReader i r = ds ↔ MissingWritten i r ds := by
  unfold missingReader MissingWritten
  have able : (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = true ↔
      r.defaulted = true ∨ ∃ m ∈ i.own, m.name = r.signature.name := by
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  have unable : ¬ (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = true ↔
      r.defaulted = false ∧ (∀ m ∈ i.own, m.name ≠ r.signature.name) := by
    rw [able, not_or, Bool.not_eq_true]
    simp only [not_exists,not_and]
  by_cases h : (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = true
  · rw [ite_eq_left h]
    have bad (d : r.defaulted = false) (n : ∀ m ∈ i.own, m.name ≠ r.signature.name) :
        False := (unable.mpr ⟨d,n⟩) h
    simp only [able.mp h,true_and,eq_comm (a := ([] : List MethodFault))]
    constructor
    · exact Or.inr
    · rintro (⟨d,n,_⟩ | same)
      · exact False.elim (bad d n)
      · exact same
  · rw [ite_eq_right h]
    have hn := unable.mp h
    have notAble := mt able.mpr h
    constructor
    · intro same
      exact Or.inl ⟨hn.1,hn.2,same.symm⟩
    · rintro (⟨_,_,same⟩ | ⟨a,_⟩)
      · exact same.symm
      · exact False.elim (notAble a)

private theorem extras_reader_exact (i : ImplMethods) (r : RoleMethods)
    (ms : List NameWindow) (ds : List MethodFault) :
    extrasReader i r ms = ds ↔ ExtrasWritten i r ms ds := by
  constructor
  · intro h
    induction ms generalizing ds with
    | nil => subst ds; exact .empty
    | cons m rest ih =>
      by_cases e : m.name = r.signature.name
      · have ee : extrasReader i r rest = ds := by simpa [extrasReader,e] using h
        exact .keep e (ih ds ee)
      · have eq : unexpectedMethod i r m :: extrasReader i r rest = ds := by
          simpa [extrasReader,e] using h
        rw [← eq]
        exact .extra e (ih _ rfl)
  · intro h
    induction h with
    | empty => rfl
    | keep e _ ih => simpa [extrasReader,e] using ih
    | extra ne _ ih =>
      simp [extrasReader,ne] at ih ⊢
      exact ih

private theorem batch_reader_exact (i : ImplMethods) (r : RoleMethods) (ds : List MethodFault) :
    batchReader i r = ds ↔ BatchWritten i r ds := by
  constructor
  · intro h
    exact ⟨missingReader i r,extrasReader i r i.own,(missing_reader_exact _ _ _).mp rfl,
      (extras_reader_exact _ _ _ _).mp rfl,h.symm⟩
  · rintro ⟨m,es,hm,he,rfl⟩
    simp [batchReader,(missing_reader_exact _ _ _).mpr hm,(extras_reader_exact _ _ _ _).mpr he]

private def rowsReader (s : LoadedMethods) (is : List ImplMethods) : Option (List MethodFault) := do
  let groups ← is.mapM (fun i => (roleReader s i).map (batchReader i))
  return groups.flatten

private theorem rows_reader_cons (s : LoadedMethods) (i : ImplMethods) (is : List ImplMethods) :
    rowsReader s (i::is) = (do
      let r ← roleReader s i
      let rest ← rowsReader s is
      return batchReader i r ++ rest) := by
  unfold rowsReader
  rw [List.mapM_cons]
  cases roleReader s i <;>
    cases is.mapM (fun j => (roleReader s j).map (batchReader j)) <;> rfl

private theorem rows_reader_exact (s : LoadedMethods) (is : List ImplMethods)
    (ds : List MethodFault) : rowsReader s is = some ds ↔ RowsWritten s is ds := by
  induction is generalizing ds with
  | nil =>
    constructor
    · intro h
      change some [] = some ds at h
      cases h
      exact .empty
    · intro h
      cases h
      rfl
  | cons i is ih =>
    rw [rows_reader_cons]
    constructor
    · intro h
      obtain ⟨r,er,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest,es,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .row ((role_reader_exact _ _ _).mp er) ((batch_reader_exact _ _ _).mp rfl)
        ((ih _).mp es)
    · intro h
      cases h with
      | row hr hb hs =>
        exact Option.bind_eq_some_iff.mpr ⟨_,(role_reader_exact _ _ _).mpr hr,
          Option.bind_eq_some_iff.mpr ⟨_,(ih _).mpr hs,
            by rw [(batch_reader_exact _ _ _).mpr hb]; rfl⟩⟩

/-- Exact list, not an equality of sets of messages. Internal use only:
callers of the pilot do not supply loaded rows. -/
theorem ordered_exact (s : LoadedMethods) (ds : List MethodFault) :
    methodFaults s = some ds ↔ OrderedFaultsWritten s ds :=
  rows_reader_exact s s.impls ds

/-- Order is attested in the original lexical roster and its byte windows. -/
theorem original_order_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    readMethodFaults files q = some ds ↔
      ∃ p s, StaticWritten files q p s ∧ OrderedFaultsWritten s ds := by
  constructor
  · intro h
    obtain ⟨p,hp,s,hs,h⟩ := by
      simpa only [readMethodFaults,Option.bind_eq_bind,Option.bind_eq_some_iff] using h
    split at h
    next ok =>
      exact ⟨p,s,⟨(lexical_pack_exact _ _ _).mp hp,(read_loaded_methods_exact _ _).mp hs,
        fun n hn => (checks_name_exact _ _).mp ((List.all_eq_true.mp ok) n hn),
        (faults_sound_complete _ _ h).1⟩,(ordered_exact _ _).mp h⟩
    · contradiction
  · rintro ⟨p,s,⟨hp,hs,hw,_⟩,order⟩
    have ok : s.tokens.all (checksName files) = true :=
      List.all_eq_true.mpr (fun n hn => (checks_name_exact _ _).mpr (hw n hn))
    simp only [readMethodFaults, Option.bind_eq_bind,(lexical_pack_exact _ _ _).mpr hp,
      (read_loaded_methods_exact _ _).mpr hs,Option.bind_some,ok,ite_true,(ordered_exact _ _).mpr order]

#print axioms ordered_exact
#print axioms original_order_exact

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
