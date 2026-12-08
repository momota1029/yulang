import Goal.SharedRecordCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SynthesizeShared

open SharedGroundModel SharedRecordCertificate

mutual
  /-- Fail on any reference to the slot being defined or to a later slot. -/
  def restrict {n : Nat} (cut : Nat) : {p : Polarity} → Ty (Fin n) p → Option (Ty (Fin cut) p)
    | _,.param i => if older : i.val<cut then some (.param ⟨i.val,older⟩) else none
    | _,.int => some .int
    | _,.bool => some .bool
    | _,.unit => some .unit
    | _,.never => some .never
    | _,.any => some .any
    | _,.nominal family => some (.nominal family)
    | _,.arrow a b => do
      let x ← restrict cut a
      let y ← restrict cut b
      some (.arrow x y)
    | _,.union a b => do
      let l ← restrict cut a
      let r ← restrict cut b
      some (.union l r)
    | _,.inter a b => do
      let l ← restrict cut a
      let r ← restrict cut b
      some (.inter l r)
    | _,.record fs => (restrictFields cut fs).map Ty.record
  termination_by structural _ t => t

  def restrictFields {n : Nat} (cut : Nat) :
      {p : Polarity} → RecordTy (Fin n) p → Option (RecordTy (Fin cut) p)
    | _,.nil => some .nil
    | _,.cons label value tail => do
      let here ← restrict cut value
      let next ← restrictFields cut tail
      some (.cons label here next)
  termination_by structural _ fs => fs
end

def definitionHint {n : Nat} (slot : Nat) : Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .subtype (.param point) target =>
    if point.val=slot then restrict slot target else none
  | _ => none

private def hasReverse {n : Nat} (bounds : List (Bound (Fin n)))
    (slot : Fin n) (target : Ty (Fin n) .producer) : Bool :=
  bounds.any fun edge =>
    match edge with
    | .subtype left (.param right) => decide (left=target ∧ right=slot)
    | _ => false

private def equalityHint {n : Nat} (bounds : List (Bound (Fin n))) (slot : Nat) :
    Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .subtype (.param point) target =>
    if point.val=slot && hasReverse bounds point target then restrict slot target else none
  | _ => none

/-- Prefer explicitly paired directions over one-sided upper shapes.
A chosen definition is only a guess. All original bounds are checked
by a separate verifier before a model is accepted. -/
def build (s : Scheme) : (count : Nat) → Table count
  | 0 => .empty
  | slot+1 =>
    let chosen := ((s.bounds.findSome? (equalityHint s.bounds slot)).orElse
      (fun _ => s.bounds.findSome? (definitionHint slot))).getD .any
    .extend (build s slot) (fun
      | .producer => chosen
      | .demand => .never)

def solve (s : Scheme) (fuel : Nat) : Option (Table s.parameters) :=
  let candidate := build s s.parameters
  if certifyWidth s candidate fuel then some candidate else none

theorem returns_verified (s : Scheme) (fuel : Nat) (answer : Table s.parameters)
    (good : solve s fuel = some answer) : TypeRelabel.Model s (expand answer) := by
  unfold solve at good
  dsimp only at good
  split at good
  · rename_i h
    have same := Option.some.inj good
    exact (congrArg (fun t => TypeRelabel.Model s (expand t)) same).mp
      (width_certificate_sound s _ _ h)
  · contradiction

theorem inhabited_if_solved (s : Scheme) (fuel : Nat) (answer : Table s.parameters)
    (good : solve s fuel = some answer) : ∃ u, s.Instance u := by
  have valid := returns_verified s fuel answer good
  refine ⟨s.body.subst (expand answer),expand answer,valid.1,?_,rfl⟩
  intro bound used
  cases bound <;> exact valid.2 _ used

theorem has_no_forward_shortcut (n : Nat) :
    (restrict n (Ty.param (Fin.last n) (p := .producer))).isNone = true := by
  simp [restrict]

private theorem unique_first {α β : Type} (items : List α) (f : α → Option β) (target : β)
    (hit : ∃ b ∈ items, f b = some target)
    (unique : ∀ b ∈ items, ∀ value, f b = some value → value=target) :
    items.findSome? f = some target := by
  induction items with
  | nil => simp at hit
  | cons b rest ih =>
    cases selected : f b with
    | some value =>
      simp [List.findSome?,selected,unique b List.mem_cons_self value selected]
    | none =>
      obtain ⟨real,member,eq⟩ := hit
      rcases List.mem_cons.mp member with rfl | later
      · rw [selected] at eq; contradiction
      · simp [List.findSome?,selected,ih ⟨real,later,eq⟩
          (fun x h => unique x (List.mem_cons_of_mem _ h))]

private theorem no_second_is_definition (n slot : Nat)
    (left : Ty (Fin (n+1)) .producer) (right : Fin (n+1)) :
    equalityHint (DuplicationBudget.binaryBounds n) slot
      (.subtype (DuplicationBudget.branch left) (.param right)) = none := rfl

private theorem zero_hint (n : Nat) :
    (DuplicationBudget.binaryBounds n).findSome? (equalityHint (DuplicationBudget.binaryBounds n) 0) =
      some .unit := by
  have seen : hasReverse (DuplicationBudget.binaryBounds n) (0 : Fin (n+1)) (.unit) = true := by
    exact List.any_eq_true.mpr ⟨.subtype .unit (.param 0),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩
  have first : equalityHint (DuplicationBudget.binaryBounds n) 0 (.subtype (.param 0) .unit) =
      some .unit := by simp [equalityHint,seen,restrict]
  change (.subtype (.param 0) .unit :: _).findSome?
    (equalityHint (DuplicationBudget.binaryBounds n) 0) = _
  simp only [List.findSome?,first]

private theorem next_hint (n k : Nat) (active : k<n) :
    (DuplicationBudget.binaryBounds n).findSome?
        (equalityHint (DuplicationBudget.binaryBounds n) (k+1)) =
      some (branchCode k .producer) := by
  let idx : Fin n := ⟨k,active⟩
  let src : Bound (Fin (n+1)) :=
    .subtype (.param idx.succ) (DuplicationBudget.branch (.param idx.castSucc))
  let backwards : Bound (Fin (n+1)) :=
    .subtype (DuplicationBudget.branch (.param idx.castSucc)) (.param idx.succ)
  have has : idx ∈ List.finRange n := by simp
  have revMem : backwards ∈ DuplicationBudget.binaryBounds n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx,has,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have revSeen : hasReverse (DuplicationBudget.binaryBounds n) idx.succ
      (DuplicationBudget.branch (.param idx.castSucc)) = true :=
    List.any_eq_true.mpr ⟨backwards,revMem,by simp [backwards]⟩
  have picked : equalityHint (DuplicationBudget.binaryBounds n) (k+1) src =
      some (branchCode k .producer) := by
    have lt : k<k+1 := Nat.lt_succ_self _
    simp only [src,equalityHint,revSeen]
    simp [idx,restrict,restrictFields,DuplicationBudget.branch,branchCode,lt,Fin.last]
  apply unique_first
  · exact ⟨src,List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx,has,List.mem_cons_self⟩),picked⟩
  · intro bound mem code chosen
    rcases List.mem_append.mp mem with head | later
    · rcases List.mem_cons.mp head with rfl | more
      · simp [equalityHint] at chosen
      · rcases List.mem_cons.mp more with rfl | no
        · contradiction
        · contradiction
    · obtain ⟨j,_,pair⟩ := List.mem_flatMap.mp later
      rcases List.mem_cons.mp pair with rfl | rest
      · by_cases same : j.val=k
        · have equal : j=idx := Fin.ext same
          subst j
          rw [picked] at chosen
          exact (Option.some.inj chosen).symm
        · simp [equalityHint,same] at chosen
      · rcases List.mem_cons.mp rest with rfl | no
        · rw [no_second_is_definition] at chosen
          cases chosen
        · contradiction

theorem binary_build_exact (n k : Nat) (inside : k≤n) :
    build (DuplicationBudget.binaryScheme n) (k+1) = towerTable k := by
  induction k with
  | zero =>
    simp only [build,DuplicationBudget.binaryScheme,zero_hint,Option.orElse_some,Option.getD_some,towerTable]
    congr 1
  | succ k ih =>
    have before := ih (Nat.le_trans (Nat.le_succ _) inside)
    have found := next_hint n k inside
    rw [build,towerTable,before]
    simp only [DuplicationBudget.binaryScheme,found,Option.orElse_some,Option.getD_some]
    congr 1
    all_goals funext p; cases p <;> rfl

private theorem certified_equal_also_width (s : Scheme) (t : Table s.parameters)
    (checked : SharedCertificate.certify s t = true) : certifyWidth s t 1 = true := by
  obtain ⟨same,bounds⟩ := Bool.and_eq_true_iff.mp checked
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro i member
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp same i member))
  · intro b mem
    have verified := List.all_eq_true.mp bounds b mem
    cases b with
    | accepts p d => contradiction
    | subtype l r =>
      have eq : SharedCertificate.readRoot t l = SharedCertificate.readRoot t r :=
        of_decide_eq_true verified
      simp [checkBound,SharedRecordCertificate.compare,eq]

theorem binary_solver_returns_shared_model (n : Nat) :
    solve (DuplicationBudget.binaryScheme n) 1 = some (towerTable n) := by
  have built : build (DuplicationBudget.binaryScheme n) (n+1) = towerTable n :=
    binary_build_exact n n (Nat.le_refl _)
  have verified := certified_equal_also_width _ _ (SharedCertificate.tower_verified n)
  unfold solve
  change (if certifyWidth (DuplicationBudget.binaryScheme n)
      (build (DuplicationBudget.binaryScheme n) (n+1)) 1 then
    some (build (DuplicationBudget.binaryScheme n) (n+1)) else none) = some (towerTable n)
  rw [built]
  simp [verified]

-- The witness/safety check runs on the shared definitions, not the
-- exponentially large trees. The second test requires actual width
-- subtyping rather than merely syntactic root equality.
#guard (solve (DuplicationBudget.binaryScheme 72) 1).isSome
#guard (solve (widthExample 71) 2).isSome

def inconsistent : Scheme := ⟨1,[.subtype (.param 0) .unit,.subtype .bool (.param 0)],.param 0⟩
#guard (solve inconsistent 4).isNone

#print axioms returns_verified
#print axioms inhabited_if_solved
#print axioms binary_solver_returns_shared_model
#print axioms has_no_forward_shortcut
end Yulang.Goal.SynthesizeShared
