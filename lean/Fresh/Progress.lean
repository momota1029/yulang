import Fresh.Pass

namespace Fresh.Refine

/-- Allocate ids 0 and 1 for new children. All surviving ids shift together. -/
def Shape.openTree : Shape → I
  | .atom b => .atom b
  | .field k => .field k (.hole 0)
  | .arr => .arr (.hole 0) (.hole 1)

def I.fill (i : Nat) (s : Shape) : I → I
  | .hole j => if i = j then s.openTree else .hole (j+2)
  | .any => .any
  | .atom b => .atom b
  | .field k a => .field k (fill i s a)
  | .arr a b => .arr (fill i s a) (fill i s b)

def next (p : Frame) (i : Nat) (s : Shape) := p.map (I.fill i s)

def extend (σ : Assignment) (i : Nat) : Assignment
  | 0 => match σ i with
    | .field _ x | .arr x _ => x
    | _ => .any
  | 1 => Small.out (σ i)
  | n+2 => σ n

theorem fill_read {σ : Assignment} {i s} (req : Shape.matches s (σ i)) (a : I) :
    (a.fill i s).read (extend σ i) = a.read σ := by
  induction a with
  | hole j =>
    by_cases eq : i = j
    · subst j
      cases s <;> cases he : σ i <;>
        simp [Shape.matches, I.fill, I.read, Shape.openTree, extend, he, Small.out] at req ⊢ <;>
        exact req
    · simp [I.fill, eq, I.read, extend]
  | _ => simp_all [I.fill, I.read]

theorem next_read {σ : Assignment} {i s} (req : Shape.matches s (σ i)) (p : Frame) :
    (next p i s).map (I.read (extend σ i)) = p.map (I.read σ) := by
  simp [next, List.map_map, Function.comp_def, fill_read req]

/-- Count non-top nodes. A forced constructor always contributes one. -/
def count : Input → Nat
  | .any => 0
  | .atom _ => 1
  | .field _ a => count a + 1
  | .arr a b => count a + count b + 1

def score (xs : List Input) := (xs.map count).sum

def weight (p : Frame) := score (p.map (I.read blank))

def forget (σ : Assignment) (i : Nat) : Assignment :=
  fun j => if i = j then .any else σ j

theorem fill_growth (a : I) (i s σ) :
    count (a.read blank) ≤ count ((a.fill i s).read blank) ∧
    (count (a.read blank) = count ((a.fill i s).read blank) →
      a.read (forget σ i) = a.read σ) := by
  induction a with
  | hole j =>
    by_cases eq : i = j <;> cases s <;>
      simp [I.fill, eq, I.read, Shape.openTree, blank, count, forget]
  | field k a ih =>
    simp only [I.fill, I.read, count]
    exact ⟨by omega, fun h => congrArg _ (ih.2 (by omega))⟩
  | arr a b ia ib =>
    simp only [I.fill, I.read, count]
    refine ⟨by omega, fun h => ?_⟩
    rw [ia.2 (by omega), ib.2 (by omega)]
  | _ => simp [I.fill, I.read, count]

theorem growth (p : Frame) (i s σ) : weight p ≤ weight (next p i s) ∧
    (weight p = weight (next p i s) → p.map (I.read (forget σ i)) = p.map (I.read σ)) := by
  induction p with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons a p ih =>
    have ha := fill_growth a i s σ
    simp only [weight, score, next, List.map_cons, List.sum_cons] at ih ⊢
    refine ⟨by omega, fun he => ?_⟩
    rw [ha.2 (by omega), ih.2 (by omega)]

theorem weight_le (p : Frame) (σ) : weight p ≤ score (p.map (I.read σ)) := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    have le : count (a.read blank) ≤ count (a.read σ) := by
      clear ih
      induction a <;> simp [I.read, count, blank] at * <;> omega
    exact Nat.add_le_add le ih

variable {Γ : Env} {e : Raw} {p : Frame}

def Represents (Γ : Env) (e : Raw) (p : Frame) (xs : List Input) :=
  (∃ t, (synth Γ e).instantiate xs = some t) ∧ ∃ σ, p.map (I.read σ) = xs

theorem necessary {xs issue} (len : p.length = e.slots) (err : run Γ e p = .error issue)
    (h : Represents Γ e p xs) {σ} (eq : p.map (I.read σ) = xs) : issue.required σ := by
  obtain ⟨t, ht⟩ := h.1
  rw [← eq] at ht
  have he := (run_ok Γ e p len).necessary σ t ht
  rw [err] at he
  exact he

theorem advance {xs i s} (len : p.length = e.slots) (err : run Γ e p = .error (.need i s))
    (h : Represents Γ e p xs) :
    Represents Γ e (next p i s) xs ∧ weight p < weight (next p i s) := by
  obtain ⟨σ, eq⟩ := h.2
  have req : s.matches (σ i) := necessary len err h eq
  refine ⟨⟨h.1, extend σ i, (next_read req p).trans eq⟩, ?_⟩
  obtain ⟨le, same⟩ := growth p i s σ
  apply Nat.lt_of_le_of_ne le
  intro he
  have no : s.matches (forget σ i i) := necessary len err h ((same he).trans eq)
  cases s <;> simp [Shape.matches, forget] at no

end Fresh.Refine
