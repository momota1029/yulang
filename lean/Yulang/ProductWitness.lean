import Yulang.DefaultTuple

/-!
§4.7b. Distinguish an incompatible supplied head from a requirement.
The finite probe may stop at any opaque child. A disagreement on one
path does not require the other children to be closed. Port numbers
denote shape representatives. Field names are interned and in the
same order at both ends.
-/
namespace Yulang.ProductWitness

open UnifiedInference.SccProjection

structure Head where
  tuple : Bool
  keys : List Nat
  child : Nat → Nat

/-- A missing head covers non-products and demand-only shapes. -/
abbrev View := Nat → Option Head

def conflict (a b : Head) : Bool :=
  a.tuple != b.tuple || a.tuple && a.keys.length != b.keys.length

def matching (a b : Head) : Bool :=
  a.tuple == b.tuple && a.keys == b.keys

/-- A nonempty path of at most d pairs of supplied heads. -/
inductive Witness (v : View) : Nat → Nat → Nat → Prop
  | here {d x y a b} : v x = some a → v y = some b →
      (a.tuple ≠ b.tuple ∨ a.tuple = true ∧ a.keys.length ≠ b.keys.length) →
      Witness v (d+1) x y
  | step {d x y a b k} : v x = some a → v y = some b →
      a.tuple = b.tuple → a.keys = b.keys → k ∈ a.keys →
      Witness v d (a.child k) (b.child k) → Witness v (d+1) x y

variable {v w : View} {d x y z : Nat} {a b : Head}

def probe (v : View) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | d+1, x, y =>
    match v x, v y with
    | some a, some b =>
      conflict a b || matching a b && a.keys.any fun k => probe v d (a.child k) (b.child k)
    | _, _ => false

theorem probe_iff : probe v d x y = true ↔ Witness v d x y := by
  constructor
  · induction d generalizing x y with
    | zero => simp [probe]
    | succ d ih =>
      rw [probe]
      cases hx : v x with
      | none => simp
      | some a =>
        cases hy : v y with
        | none => simp
        | some b =>
          simp only [conflict, matching, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
            beq_iff_eq, List.any_eq_true]
          rintro (h | ⟨⟨ht, hk⟩, k, key, rest⟩)
          · exact .here hx hy h
          · exact .step hx hy ht hk key (ih rest)
  · intro h
    induction h with
    | here hx hy h =>
      rw [probe, hx, hy]
      simp [conflict, h]
    | step hx hy ht hk key _ ih =>
      rw [probe, hx, hy]
      simp only [matching, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
      exact .inr ⟨⟨ht, hk⟩, _, key, ih⟩

theorem unknown_left (h : v x = none) : ¬ Witness v d x y := by
  cases d <;> simp [← probe_iff, probe, h]

theorem preserves (h : Witness v d x y)
    (more : ∀ i a, v i = some a → w i = some a) : Witness w d x y := by
  induction h with
  | here hx hy clash => exact .here (more _ _ hx) (more _ _ hy) clash
  | step hx hy ht hk key _ ih => exact .step (more _ _ hx) (more _ _ hy) ht hk key ih

theorem record_width (hx : v x = some a) (hy : v y = some b)
    (ha : a.tuple = false) (hb : b.tuple = false) (h : a.keys ≠ b.keys) :
    ¬ Witness v d x y := by
  cases d <;> simp [← probe_iff, probe, hx, hy, conflict, matching, ha, hb, h]

theorem unequal {α : Type} (le : α → α → Prop) (left right : List α)
    (hx : v x = some a) (hy : v y = some b) (ha : a.tuple) (_hb : b.tuple)
    (hl : a.keys.length = left.length) (hr : b.keys.length = right.length)
    (hne : left.length ≠ right.length) :
    Witness v (d+1) x y ∧ ¬ DefaultTuple.Compatible le left right ∧
    ∀ j out, ¬ DefaultTuple.Project le left right j out := by
  refine ⟨.here hx hy (.inr ⟨ha, ?_⟩), ?_, DefaultTuple.no_project_of_length_ne le left right hne⟩
  · rwa [hl, hr]
  · rintro ⟨h, _⟩
    exact hne h

theorem swap (h : Witness v d x y) : Witness v d y x := by
  induction h with
  | @here d x y a b hx hy clash =>
    refine .here hy hx ?_
    rcases clash with hne | ⟨ht, hne⟩
    · exact .inl (Ne.symm hne)
    · by_cases other : b.tuple = true
      · exact .inr ⟨other, Ne.symm hne⟩
      · exact .inl (fun same => other (same.trans ht))
  | step hx hy ht hk key _ ih =>
    exact .step hy hx ht.symm hk.symm (hk ▸ key) ih

theorem irreflexive : ¬ Witness v d x x := by
  induction d generalizing x with
  | zero => intro h; cases h
  | succ d ih =>
    intro h
    cases h with
    | here hx hy clash =>
      cases Option.some.inj (hx.symm.trans hy)
      simp at clash
    | step hx hy _ _ _ rest =>
      cases Option.some.inj (hx.symm.trans hy)
      exact ih rest

/-- Only discard a skeleton when equality was established down
to every visible head. Exhausting depth is inconclusive. -/
def same (v : View) : Nat → Nat → Nat → Bool
  | 0, x, y => x == y
  | d+1, x, y =>
    match v x, v y with
    | none, none => true
    | some a, some b =>
      matching a b && a.keys.all fun k => same v d (a.child k) (b.child k)
    | _, _ => false

theorem replace (h : same v d x y) : probe v d x z = probe v d y z := by
  induction d generalizing x y z with
  | zero => simp [probe]
  | succ d ih =>
    rw [same] at h
    rw [probe, probe]
    cases hx : v x <;> cases hy : v y <;> simp [hx, hy, matching] at h ⊢
    case some.some a b =>
      obtain ⟨⟨ht, hk⟩, rest⟩ := h
      cases v z with
      | none => rfl
      | some c =>
        have he : (a.keys.any fun k => probe v d (a.child k) (c.child k)) =
            (b.keys.any fun k => probe v d (b.child k) (c.child k)) := by
          rw [← hk]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          constructor
          · rintro ⟨k, key, p⟩
            exact ⟨k, key, (ih (rest k key)).symm ▸ p⟩
          · rintro ⟨k, key, p⟩
            exact ⟨k, key, (ih (rest k key)) ▸ p⟩
        simp only [he]
        simp only [conflict, ht, hk]

theorem dedup (h : same v d x y) : Witness v d x z ↔ Witness v d y z := by
  rw [← probe_iff, ← probe_iff, replace h]

theorem same_self (v : View) (d x : Nat) : same v d x x := by
  induction d generalizing x with
  | zero => simp [same]
  | succ d ih =>
    rw [same]
    cases v x <;> simp [matching, ih]

/-- Shape representatives and supplied fields on the actual solve. -/
abbrev Rows := List (Nat × Bool × List (Nat × Nat))

def view (rows : Rows) : View := fun x => do
  let (tuple, fields) ← rows.lookup x
  return ⟨tuple, fields.map Prod.fst, fun k => (fields.lookup k).getD 0⟩

inductive Result where
  | disagree | compatible | equal
  deriving DecidableEq

def classify (v : View) (d x y : Nat) : Result :=
  if probe v d x y then .disagree else if same v d x y then .equal else .compatible

def check (rows : Rows) (d x y : Nat) (result : Result) :=
  decide (classify (view rows) d x y = result)

theorem checked_iff {rows : Rows} {result : Result}
    (h : check rows d x y result) :
    result = .disagree ↔ Witness (view rows) d x y := by
  unfold check at h
  rw [decide_eq_true_eq] at h
  rw [← h, ← probe_iff]
  unfold classify
  split <;> simp_all <;> split <;> simp_all

theorem checked_equal {rows : Rows} (h : check rows d x y .equal) :
    ¬ Witness (view rows) d x y ∧
    ∀ z, Witness (view rows) d x z ↔ Witness (view rows) d y z := by
  refine ⟨fun w => Result.noConfusion ((checked_iff h).mpr w), ?_⟩
  simp [check, classify] at h
  intro z
  apply dedup
  split at h <;> simp_all

end Yulang.ProductWitness
