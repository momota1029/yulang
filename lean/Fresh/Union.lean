import Fresh.Feedback

namespace Fresh.Union
open Companion Qualified

/-- A monomorphic group shares one payload parameter. A binding ID names
    the body of a method. Cast IDs are applicable conversions in scope. -/
structure Registry where
  methods : Owner → String → List Nat
  casts : Owner → Owner → List Nat

def providers (d : Registry) (xs : List Owner) (k : String) :=
  xs.filter fun x => !(d.methods x k).isEmpty

def CanCast (d : Registry) (x y : Owner) :=
  x = y ∨ ∃ i, Only (d.casts x y) i

def convertible (d : Registry) (x y : Owner) : Bool :=
  decide (x = y) || (unique (d.casts x y)).isSome

theorem convertible_exact (d x y) : convertible d x y = true ↔ CanCast d x y := by
  simp only [convertible, CanCast, Bool.or_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists, unique_exact]

/-- Diagnostics distinguish the lookup phase from the conversion boundary. -/
inductive Failure where
  | missing
  | ambiguousOwner
  | ambiguousBinding
  | invalidCast
  deriving DecidableEq, Repr

def choose (d : Registry) (xs : List Owner) (k : String) : Except Failure (Owner × Nat) :=
  let os := providers d xs k
  match unique os with
  | none => .error (if os.isEmpty then .missing else .ambiguousOwner)
  | some y =>
    match unique (d.methods y k) with
    | none => .error .ambiguousBinding
    | some m =>
      if xs.all (fun x => convertible d x y) then .ok (y, m)
      else .error .invalidCast

/-- No alternative receiver with a member of this name is allowed, even
    when all conversions to the selected owner exist. -/
def Selects (d : Registry) (xs : List Owner) (k : String) (y : Owner) (m : Nat) :=
  y ∈ xs ∧ Only (d.methods y k) m ∧
  (∀ x ∈ xs, ∀ j ∈ d.methods x k, x = y) ∧
  ∀ x ∈ xs, CanCast d x y

private theorem provider_mem (d xs k x) :
    x ∈ providers d xs k ↔ x ∈ xs ∧ ∃ j, j ∈ d.methods x k := by
  simp only [providers, List.mem_filter]
  cases d.methods x k with
  | nil => simp
  | cons j l => simp [show ∃ i, i = j ∨ i ∈ l from ⟨j, .inl rfl⟩]

private theorem selection_iff (d xs k y m) :
    Selects d xs k y m ↔ unique (providers d xs k) = some y ∧
      unique (d.methods y k) = some m ∧ (xs.all fun x => convertible d x y) = true := by
  rw [unique_exact, unique_exact, List.all_eq_true]
  simp only [convertible_exact]
  constructor
  · rintro ⟨hy, hm, only, casts⟩
    refine ⟨⟨(provider_mem _ _ _ _).mpr ⟨hy, m, hm.1⟩, ?_⟩, hm, casts⟩
    intro x hx
    obtain ⟨mem, j, hj⟩ := (provider_mem _ _ _ _).mp hx
    exact only x mem j hj
  · rintro ⟨⟨hy, only⟩, hm, casts⟩
    exact ⟨((provider_mem _ _ _ _).mp hy).1, hm, fun x hx i hi =>
      only x ((provider_mem _ _ _ _).mpr ⟨hx, i, hi⟩), casts⟩

theorem choose_exact (d xs k y m) :
    choose d xs k = .ok (y,m) ↔ Selects d xs k y m := by
  rw [selection_iff]
  constructor
  · simp only [choose]
    split
    · intro h; contradiction
    · rename_i a ha
      split
      · intro h; contradiction
      · rename_i b hb
        split
        · rename_i ok; intro h; cases h; exact ⟨ha, hb, ok⟩
        · intro h; contradiction
  · rintro ⟨a,b,c⟩; simp only [choose, a, b, c, ↓reduceIte]

theorem choose_invariant (d k y m) {xs ys} (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    choose d xs k = .ok (y,m) ↔ choose d ys k = .ok (y,m) := by
  simp only [choose_exact, Selects, same]

end Fresh.Union
