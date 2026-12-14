import Fresh.ProductMatrix

/-! §3b.3–4. A typed product is a tree of independent scalar positions.
    Missing a product evaluates the test on that row's replacement as a
    whole. None of its columns may observe a synthetic child value. -/
namespace Fresh.ProductCoverage.Tree
open Matrix
open IntegerCoverage (Span)

inductive Shape where
  | bit
  | int
  | pair (left right : Shape)
  | field (child : Shape)

def Value : Shape → Type
  | .bit => Bool
  | .int => Int
  | .pair a b => Value a × Value b
  | .field a => Option (Value a)

-- The missing branch either fails or tests this literal replacement.
-- Omitted paths may use a wildcard with an arbitrary replacement.
def Test : Shape → Type
  | .bit => Bool → Bool
  | .int => List Span
  | .pair a b => Test a × Test b
  | .field a => Option (Value a) × Test a

def accepts : (s : Shape) → Test s → Value s → Bool
  | .bit, t, x => t x
  | .int, t, x => t.any (hit (reached (some x)))
  | .pair a b, t, x => accepts a t.1 x.1 && accepts b t.2 x.2
  | .field a, t, x => (x.or t.1).any (accepts a t.2)

def InSpans (t : List Span) (x : Int) := ∃ i ∈ t, IntegerCoverage.Within i x

def MatchesValue : (s : Shape) → Test s → Value s → Prop
  | .bit, t, x => t x = true
  | .int, t, x => InSpans t x
  | .pair a b, t, x => MatchesValue a t.1 x.1 ∧ MatchesValue b t.2 x.2
  | .field a, t, x => ∃ v, (x = some v ∨ (x = none ∧ t.1 = some v)) ∧ MatchesValue a t.2 v

theorem accepts_iff (s : Shape) (t : Test s) (x : Value s) :
    accepts s t x = true ↔ MatchesValue s t x := by
  induction s with
  | bit => rfl
  | int =>
    have eq (ss : List Span) (i : Int) :
        ss.any (hit (reached (some i))) = true ↔ InSpans ss i := by simp [InSpans,hit_iff]
    exact eq t x
  | pair a b ha hb => simp [accepts,MatchesValue,ha,hb]
  | field a ih =>
    rw [accepts,MatchesValue]
    cases x <;> cases e : t.1 <;> simp [Option.or,ih,Value,e] at *

variable {B : Type u}

def column : (s : Shape) → (B → Test s) → Axis B
  | .bit, t => .bits t
  | .int, t => .ranges t
  | .pair a b, t => .pair (column a (fun r => (t r).1)) (column b (fun r => (t r).2))
  | .field a, t => .optional (fun r => (t r).1.any (accepts a (t r).2))
      (column a (fun r => (t r).2))

def encode : (s : Shape) → (t : B → Test s) → Value s → (column s t).Domain
  | .bit, _, x => x
  | .int, _, x => x
  | .pair a b, t, x => (encode a (fun r => (t r).1) x.1,encode b (fun r => (t r).2) x.2)
  | .field a, t, x => x.map (encode a (fun r => (t r).2))

theorem onto (s : Shape) (t : B → Test s) (y : (column s t).Domain) :
    ∃ x, encode s t x = y := by
  induction s with
  | bit | int => exact ⟨y,rfl⟩
  | pair a b ha hb =>
    obtain ⟨x,h⟩ := ha (fun r => (t r).1) y.1
    obtain ⟨z,k⟩ := hb (fun r => (t r).2) y.2
    exact ⟨(x,z),congr (congrArg Prod.mk h) k⟩
  | field a ih =>
    cases y with
    | none => exact ⟨none,rfl⟩
    | some v =>
      obtain ⟨x,h⟩ := ih (fun r => (t r).2) v
      exact ⟨some x,congrArg some h⟩

theorem compiled (s : Shape) (t : B → Test s) (x : Value s) (r : B) :
    (column s t).accept r (encode s t x) = accepts s (t r) x := by
  induction s with
  | bit | int => rfl
  | pair a b ha hb =>
    exact congr (congrArg Bool.and (ha (fun r => (t r).1) x.1)) (hb (fun r => (t r).2) x.2)
  | field a ih =>
    cases x with
    | none => rfl
    | some x => exact ih (fun r => (t r).2) x

def check (s : Shape) (t : B → Test s) (rows : List B) (guarded : B → Bool) :=
  unguarded [column s t] rows guarded

theorem exact_coverage (s : Shape) (t : B → Test s) (rows : List B) (guarded : B → Bool) :
    check s t rows guarded = true ↔
    ∀ x, ∃ r ∈ rows, guarded r = false ∧ MatchesValue s (t r) x := by
  rw [check,coverage]
  constructor
  · intro ok x
    obtain ⟨r,m,g,h⟩ := ok (encode s t x,())
    exact ⟨r,m,g,(accepts_iff ..).mp ((compiled s t x r).symm.trans h.1)⟩
  · intro cover y
    obtain ⟨x,h⟩ := onto s t y.1
    obtain ⟨r,m,g,k⟩ := cover x
    exact ⟨r,m,g,(congrArg ((column s t).accept r) h.symm).trans
      ((compiled s t x r).trans ((accepts_iff ..).mpr k)),trivial⟩

/-- The present-input obligation does not constrain every default.
    With the parent missing, for each sibling input some arm must
    match its own replacement and that same sibling input. -/
theorem obligations (s u : Shape) (pattern : B → Test s) (other : B → Test u)
    (fallback : B → Option (Value s)) (rows : List B) (guarded : B → Bool) :
    check (.pair (.field s) u) (fun r => ((fallback r,pattern r),other r)) rows guarded =
      true ↔
    (∀ x y, ∃ r ∈ rows, guarded r = false ∧ MatchesValue s (pattern r) x ∧
        MatchesValue u (other r) y) ∧
    (∀ y, ∃ r ∈ rows, guarded r = false ∧
        (∃ v, fallback r = some v ∧ MatchesValue s (pattern r) v) ∧ MatchesValue u (other r) y) := by
  refine (exact_coverage (.pair (.field s) u) (fun r => ((fallback r,pattern r),other r))
    rows guarded).trans ?_
  constructor
  · intro cover
    constructor
    · intro x y
      obtain ⟨r,m,g,⟨v,eq,h⟩,k⟩ := cover (some x,y)
      have same : x = v := Option.some.inj
        (eq.resolve_right fun t => nomatch t.1)
      exact ⟨r,m,g,same.symm ▸ h,k⟩
    · intro y
      obtain ⟨r,m,g,⟨v,eq,h⟩,k⟩ := cover (none,y)
      exact ⟨r,m,g,⟨v,(eq.resolve_left (fun t => nomatch t)).2,h⟩,k⟩
  · rintro ⟨present,absent⟩ ⟨x,y⟩
    cases x with
    | none =>
      obtain ⟨r,m,g,⟨v,eq,h⟩,k⟩ := absent y
      exact ⟨r,m,g,⟨v,.inr ⟨rfl,eq⟩,h⟩,k⟩
    | some x =>
      obtain ⟨r,m,g,h,k⟩ := present x y
      exact ⟨r,m,g,⟨x,.inl rfl,h⟩,k⟩

end Fresh.ProductCoverage.Tree
