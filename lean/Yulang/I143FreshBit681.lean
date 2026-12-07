import Yulang.I143StableTagSupport681

/-! Directional comparison with homogeneous tag bundles. Fresh tags
are all the same burden in the target direction, and cannot help in
the source direction, even for a role observation naming many tags. -/
namespace Yulang.I143.C681.FreshBit

open Common (Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open Rectangles (T)
open AdaptiveTags (tags next below_next next_fresh swap swap_left swap_twice swap_fixes swap_else)
open TagBundles (bundle)
open TagSlots (normalize invariant range above stable)

abbrev Obs := CommonFinite.Observation Row
abbrev Env := CommonFinite.Environment Row

def atom (rich : Bool) (i : Nat) : T := .variant i (if rich then .base .bool else .bottom)

theorem atom_commutes (rich : Bool) (f : Nat → Nat) (i : Nat) :
    TagEquivariance.ty f (atom rich i) = atom rich (f i) := by
  cases rich <;> rfl

def trim (S xs : List Nat) : List Nat := xs.filter (fun i => decide (i ∈ S))

theorem mem_trim (S xs : List Nat) (i : Nat) : i ∈ trim S xs ↔ i ∈ xs ∧ i ∈ S := by simp [trim]

def extra (S xs : List Nat) : List Nat :=
  if xs.any (fun i => !(decide (i ∈ S))) then [next S] else []

theorem mem_extra (S xs : List Nat) (i : Nat) :
    i ∈ extra S xs ↔ i = next S ∧ ∃ j ∈ xs, j ∉ S := by
  have h : xs.any (fun i => !(decide (i ∈ S))) = true ↔ ∃ j ∈ xs, j ∉ S := by
    rw [List.any_eq_true]
    simp
  unfold extra
  by_cases yes : xs.any (fun i => !(decide (i ∈ S))) = true
  · simp [yes,h.mp yes]
  · have no : ¬ ∃ j ∈ xs, j ∉ S := fun y => yes (h.mpr y)
    simp [yes,no]

def representative (S xs : List Nat) : List Nat := trim S xs ++ extra S xs

theorem mem_representative (S xs : List Nat) (i : Nat) :
    i ∈ representative S xs ↔ (i ∈ xs ∧ i ∈ S) ∨
      (i = next S ∧ ∃ j ∈ xs, j ∉ S) := by
  simp only [representative,List.mem_append,mem_trim,mem_extra]

theorem bundle_probe (xs : List Nat) (rich : Bool) (r : Nat) (e : Env) (o : Obs) :
    ProbeAt rowLe r e (bundle rich xs) o ↔
      o = .trivial ∨ ∃ i ∈ xs, ProbeAt rowLe r e (atom rich i) o := by
  induction xs with
  | nil => cases r <;> cases o <;> simp [bundle,ProbeAt,ProbeStep,MaskedProbeStep]
  | cons i xs ih =>
    have step := CommonFinite.probeAt_inter (leRow := rowLe) (env := e) r (atom rich i) (bundle rich xs) o
    change ProbeAt rowLe r e (.inter (atom rich i) (bundle rich xs)) o ↔ _
    rw [step,ih]
    constructor
    · rintro (here | triv | ⟨j,m,there⟩)
      · exact Or.inr ⟨i,List.mem_cons_self,here⟩
      · exact Or.inl triv
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ m,there⟩
    · rintro (triv|⟨j,m,there⟩)
      · exact Or.inr (Or.inl triv)
      · rcases List.mem_cons.mp m with rfl | rest
        · exact Or.inl there
        · exact Or.inr (Or.inr ⟨j,rest,there⟩)

def visibleTags (e : Env) : Obs → List Nat
  | .variant i _ => [i]
  | .role name => (e.roles name).filterMap fun h => match h with
    | .variant i => some i
    | _ => none
  | _ => []

theorem tag_seen (rich : Bool) (i r : Nat) (e : Env) (o : Obs) (real : o ≠ .trivial)
    (seen : ProbeAt rowLe r e (atom rich i) o) : i ∈ visibleTags e o := by
  cases o <;> try contradiction
  case role key =>
    have role : ProducerContextual.Head.variant i ∈ e.roles key := by cases r <;> exact seen
    exact List.mem_filterMap.mpr ⟨.variant i,role,rfl⟩
  case variant label child =>
    have eq : i = label := by
      cases r <;> exact seen.1
    exact List.mem_singleton.mpr eq
  all_goals cases r <;> contradiction

theorem protected_mem (S : List Nat) (k : Nat) (xs : List Nat) (ok : above S k)
    {i : Nat} (protectedName : i ∈ S) :
    i ∈ normalize S k xs ↔ i ∈ xs := by
  apply invariant S k xs ok (fun vs => i ∈ vs)
  intro a b na nb vs
  have fixed : swap a b i = i := swap_else _ _ _
    (fun h => na (h ▸ protectedName)) (fun h => nb (h ▸ protectedName))
  constructor
  · intro h
    obtain ⟨j,moved,eq⟩ := List.mem_map.mp h
    have rev := congrArg (swap a b) eq
    rw [swap_twice,fixed] at rev
    exact rev ▸ moved
  · intro mem
    exact List.mem_map.mpr ⟨i,mem,fixed⟩

private theorem stable_widen {S S' : List Nat} {P : List Nat → Prop}
    (incl : S ⊆ S') (h : stable S P) : stable S' P := by
  intro i j ni nj vs
  exact h i j (fun m => ni (incl m)) (fun m => nj (incl m)) vs

theorem source_trim (S xs : List Nat) (Q : T) (rich : Bool) (r : Nat)
    (supported : tags Q ⊆ S) :
    ProducerLeAt rowLe r (bundle rich xs) Q ↔ ProducerLeAt rowLe r (bundle rich (trim S xs)) Q := by
  rw [producerLeAt_iff_probe r _ _,producerLeAt_iff_probe r _ _]
  constructor
  · intro valid e o seesQ
    let start := next (S ++ visibleTags e o)
    have ok : above S start := fun i m => below_next _ _ (List.mem_append_left _ m)
    let P := fun vs => ProducerLeAt rowLe r (bundle rich vs) Q
    have moves : stable S P := stable_widen supported
      (TagBundles.source_stable Q (bundle rich) r (TagBundles.bundle_commutes rich))
    have norm : P (normalize S start xs) :=
      (invariant S start xs ok P moves).mpr ((producerLeAt_iff_probe r _ _).mpr valid)
    apply (bundle_probe _ rich r e o).mpr
    rcases (bundle_probe _ rich r e o).mp
      ((producerLeAt_iff_probe r _ _).mp norm e o seesQ) with triv | ⟨i,m,observes⟩
    · exact Or.inl triv
    · by_cases nontriv : o = .trivial
      · exact Or.inl nontriv
      · have seen := tag_seen rich i r e o nontriv observes
        have low : i < start := below_next _ _ (List.mem_append_right _ seen)
        rcases range S start xs ok i m with old | fresh
        · exact Or.inr ⟨i,(mem_trim S xs i).mpr ⟨(protected_mem S start xs ok old).mp m,old⟩,observes⟩
        · exact False.elim (Nat.not_le_of_gt low fresh.1)
  · intro valid e o seesQ
    apply (bundle_probe _ rich r e o).mpr
    rcases (bundle_probe _ rich r e o).mp (valid e o seesQ) with triv | ⟨i,m,yes⟩
    · exact Or.inl triv
    · exact Or.inr ⟨i,((mem_trim _ _ _).mp m).1,yes⟩

theorem target_atoms (xs : List Nat) (Q : T) (rich : Bool) (r : Nat) :
    ProducerLeAt rowLe r Q (bundle rich xs) ↔
      ∀ i ∈ xs, ProducerLeAt rowLe r Q (atom rich i) := by
  constructor
  · intro all i m
    apply (producerLeAt_iff_probe r _ _).mpr
    intro e o seen
    exact (producerLeAt_iff_probe r _ _).mp all e o
      ((bundle_probe _ rich r e o).mpr (Or.inr ⟨i,m,seen⟩))
  · intro all
    apply (producerLeAt_iff_probe r _ _).mpr
    intro e o seen
    rcases (bundle_probe _ rich r e o).mp seen with rfl | ⟨i,m,one⟩
    · exact CommonFinite.probeAt_trivial _ _
    · exact (producerLeAt_iff_probe r _ _).mp (all i m) e o one

private theorem fresh_shift (S : List Nat) (Q : T) (rich : Bool) (r i j : Nat)
    (supported : tags Q ⊆ S) (ni : i ∉ S) (nj : j ∉ S) :
    ProducerLeAt rowLe r Q (atom rich i) ↔ ProducerLeAt rowLe r Q (atom rich j) := by
  have ordered := TagEquivariance.order (swap i j) (swap_twice i j) r Q (atom rich i)
  rw [swap_fixes Q i j (fun m => ni (supported m)) (fun m => nj (supported m)),
    atom_commutes,swap_left] at ordered
  exact ordered.symm

theorem target_representative (S xs : List Nat) (Q : T) (rich : Bool) (r : Nat)
    (supported : tags Q ⊆ S) :
    ProducerLeAt rowLe r Q (bundle rich xs) ↔
      ProducerLeAt rowLe r Q (bundle rich (representative S xs)) := by
  rw [target_atoms,target_atoms]
  constructor
  · intro old i m
    rcases (mem_representative S xs i).mp m with ⟨same,_⟩ | ⟨rfl,j,member,absent⟩
    · exact old i same
    · exact (fresh_shift S Q rich r j _ supported absent (next_fresh S)).mp (old j member)
  · intro moved i m
    by_cases keep : i ∈ S
    · exact moved i ((mem_representative S xs i).mpr (Or.inl ⟨m,keep⟩))
    · have witness : next S ∈ representative S xs :=
        (mem_representative S xs _).mpr (Or.inr ⟨rfl,i,m,keep⟩)
      exact (fresh_shift S Q rich r _ i supported (next_fresh S) keep).mp (moved _ witness)

private theorem protected_representative (S xs : List Nat) (i : Nat) :
    i ∈ trim S (representative S xs) ↔ i ∈ trim S xs := by
  rw [mem_trim,mem_representative,mem_trim]
  constructor
  · rintro ⟨⟨mem,keep⟩ | ⟨rfl,_⟩,found⟩
    · exact ⟨mem,keep⟩
    · exact False.elim (next_fresh S found)
  · rintro ⟨mem,found⟩
    exact ⟨Or.inl ⟨mem,found⟩,found⟩

private theorem bundle_mems (a b : List Nat) (rich : Bool) (r : Nat) (Q : T)
    (same : ∀ i, i ∈ a ↔ i ∈ b) :
    ProducerLeAt rowLe r (bundle rich a) Q ↔ ProducerLeAt rowLe r (bundle rich b) Q := by
  rw [producerLeAt_iff_probe,producerLeAt_iff_probe]
  constructor
  · intro left e o seen
    apply (bundle_probe _ rich r e o).mpr
    rcases (bundle_probe _ rich r e o).mp (left e o seen) with yes | ⟨i,m,one⟩
    · exact Or.inl yes
    · exact Or.inr ⟨i,(same i).mp m,one⟩
  · intro right e o seen
    apply (bundle_probe _ rich r e o).mpr
    rcases (bundle_probe _ rich r e o).mp (right e o seen) with yes | ⟨i,m,one⟩
    · exact Or.inl yes
    · exact Or.inr ⟨i,(same i).mpr m,one⟩

theorem source_representative (S xs : List Nat) (Q : T) (rich : Bool) (r : Nat)
    (supported : tags Q ⊆ S) :
    ProducerLeAt rowLe r (bundle rich xs) Q ↔
      ProducerLeAt rowLe r (bundle rich (representative S xs)) Q :=
  (source_trim S xs Q rich r supported).trans
    ((bundle_mems _ _ rich r Q (fun i => (protected_representative S xs i).symm)).trans
      (source_trim S (representative S xs) Q rich r supported).symm)

end Yulang.I143.C681.FreshBit
