import Fresh.EffectActivation

/-! Index rows by the declaring act. Grouping is total and keeps each
    runtime occurrence with its operation and signed coordinates. -/
namespace Fresh.Effect

theorem Permission.by_parent (m : Permission) {x y : Key} (same : x.parent = y.parent) :
    m.allows x = m.allows y := by
  cases m <;> simp [allows,same]

namespace Events
variable {n : Nat}

def parents : Events n → List Nat
  | [] => []
  | x :: xs =>
    let rest := parents xs
    if x.key.parent ∈ rest then rest else x.key.parent :: rest

theorem unique (xs : Events n) : xs.parents.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [parents]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem parent_iff (xs : Events n) (p : Nat) :
    p ∈ xs.parents ↔ ∃ o ∈ xs, o.key.parent = p := by
  induction xs with
  | nil => simp [parents]
  | cons x xs ih =>
    simp only [parents,List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]
    split
    · rename_i m
      exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ m) id⟩
    · rw [List.mem_cons,eq_comm (a := p)]

def bucket (xs : Events n) (p : Nat) := xs.filter (fun o => o.key.parent == p)

def grouped (xs : Events n) := xs.parents.map (fun p => (p,xs.bucket p))

theorem bucket_iff (xs : Events n) (p) (o) :
    o ∈ xs.bucket p ↔ o ∈ xs ∧ o.key.parent = p := by
  simp [bucket]

theorem grouped_exact (xs : Events n) (o) :
    o ∈ xs.grouped.flatMap Prod.snd ↔ o ∈ xs := by
  simp only [grouped,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,_,rfl⟩,mem⟩
    exact ((bucket_iff _ _ _).mp mem).1
  · intro h
    exact ⟨_,⟨_,(parent_iff _ _).mpr ⟨o,h,rfl⟩,rfl⟩,(bucket_iff _ _ _).mpr ⟨h,rfl⟩⟩

theorem after_arm (xs : Events n) (key : Key) (pat : Pattern) (p) :
    p ∈ (remaining xs (raw key) pat).parents ↔
      ∃ o ∈ xs.bucket p, o ≠ raw key ∨ pat.covers = false := by
  simp only [parent_iff,bucket_iff,remaining_exact,residual,denotes]
  constructor
  · rintro ⟨o,⟨m,left⟩,eq⟩; exact ⟨o,⟨m,eq⟩,left⟩
  · rintro ⟨o,⟨m,eq⟩,left⟩; exact ⟨o,⟨m,left⟩,eq⟩

theorem sibling_survives (xs : Events n) {x y : Key} (mem : raw x ∈ xs)
    (same : x.parent = y.parent) (different : x.op ≠ y.op) :
    raw x ∈ (remaining xs (raw y) .total).bucket y.parent := by
  rw [bucket_iff,remaining_exact]
  exact ⟨⟨mem,.inl fun e => different (congrArg (fun o => o.key.op) e)⟩,same⟩

end Events
end Fresh.Effect
