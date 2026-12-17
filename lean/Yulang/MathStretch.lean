/-! Integer geometry for the vertical constructions in yumark-math-script.yu.
Measurements are already scaled. Each original part occurs once, and each
extender gets the same number of additional copies. -/
namespace Yulang.MathStretch

/-- Keep the first adequate height. The final fallback is only used if
the whole list was too short. No ordering assumption about ink heights. -/
def scan (need base : Nat) (sizes : List Nat) :=
  sizes.foldl (fun a b => if a < need then b else a) base

theorem first_fit (need base : Nat) (sizes : List Nat) :
    let h := scan need base sizes
    (h < need ∧ ∀ x ∈ base :: sizes, x < need) ∨
    (need ≤ h ∧ ∃ before after, base :: sizes = before ++ h :: after ∧
      ∀ x ∈ before, x < need) := by
  have keep (l : List Nat) (a : Nat) (ok : need ≤ a) : scan need a l = a := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa [scan, Nat.not_lt.mpr ok] using ih
  dsimp only
  induction sizes generalizing base with
  | nil =>
    by_cases h : base < need
    · exact .inl ⟨h, by simpa using h⟩
    · exact .inr ⟨Nat.le_of_not_lt h, [], [], rfl, by simp⟩
  | cons x xs ih =>
    by_cases h : base < need
    · have step : scan need base (x :: xs) = scan need x xs := by simp [scan, h]
      rw [step]
      rcases ih x with ⟨short, all⟩ | ⟨ok, l, r, eq, all⟩
      · exact .inl ⟨short, List.forall_mem_cons.mpr ⟨h, all⟩⟩
      · exact .inr ⟨ok, base :: l, r, by rw [eq]; rfl, List.forall_mem_cons.mpr ⟨h, all⟩⟩
    · have ok := Nat.le_of_not_lt h
      rw [keep _ base ok]
      exact .inr ⟨ok, [], _, rfl, by simp⟩

structure Part where
  low : Nat
  high : Nat
  advance : Nat
  extend : Bool

/-- At the minimum feasible overlap, span is the added height and
room is how much more of it can be overlapped. -/
structure Joint where
  span : Nat
  room : Nat

def joint (floor prev : Nat) (p : Part) : Joint :=
  let cap := min prev p.low
  let used := min cap floor
  ⟨p.advance - used, cap - used⟩

theorem connection (floor prev : Nat) (p : Part) (cut : Nat)
    (ok : cut ≤ (joint floor prev p).room) :
    let cap := min prev p.low
    let overlap := min cap floor + cut
    min cap floor ≤ overlap ∧ overlap ≤ prev ∧ overlap ≤ p.low ∧
      (cap < floor → overlap = cap) := by
  simp only [joint] at ok
  dsimp
  omega

/-- The first copy connects to the preceding part. Each subsequent
copy connects to its own predecessor of the same kind. -/
def expand (floor n prev : Nat) : List Part → List Joint
  | [] => []
  | p :: ps =>
    joint floor prev p :: (List.replicate (if p.extend then n else 0)
      (joint floor p.high p) ++ expand floor n p.high ps)

def gain (floor : Nat) (f : Joint → Nat) (ps : List Part) :=
  (ps.map (fun p => if p.extend then f (joint floor p.high p) else 0)).sum

theorem expanded_sum (floor n prev : Nat) (ps : List Part) (f : Joint → Nat) :
    ((expand floor n prev ps).map f).sum =
    ((expand floor 0 prev ps).map f).sum + n * gain floor f ps := by
  have rep (k a : Nat) : (List.replicate k a).sum = k * a := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  induction ps generalizing prev with
  | nil => simp [expand, gain]
  | cons p ps ih =>
    simp only [expand, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_replicate, rep, ih, gain, Nat.mul_add]
    cases p.extend <;> simp <;> omega

def copies (need span grow : Nat) : Nat :=
  if need ≤ span then 0 else (need - span + grow - 1) / grow

theorem copies_le (need span grow n : Nat) (can : need ≤ span ∨ 0 < grow) :
    copies need span grow ≤ n ↔ need ≤ span + n * grow := by
  by_cases fit : need ≤ span
  · simp [copies, fit, Nat.le_add_right_of_le fit]
  · have pos := can.resolve_left fit
    rw [copies, ite_eq_right fit, Nat.div_le_iff_le_mul pos]
    omega

/-- Integer apportionment uses differences of cumulative quotients. -/
def cuts (total shrink : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | u, c :: cs =>
    ((u+c)*shrink/total - u*shrink/total) :: cuts total shrink (u+c) cs

def Fits : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ Fits as bs
  | _, _ => False

theorem cuts_spec (total shrink used : Nat) (caps : List Nat)
    (bound : shrink ≤ total) :
    Fits (cuts total shrink used caps) caps ∧
    (cuts total shrink used caps).sum + used*shrink/total =
      (used+caps.sum)*shrink/total := by
  induction caps generalizing used with
  | nil => simp [cuts, Fits]
  | cons c cs ih =>
    obtain ⟨rest, eq⟩ := ih (used+c)
    have mono : used*shrink/total ≤ (used+c)*shrink/total :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have upper : (used+c)*shrink/total ≤ used*shrink/total + c := by
      by_cases hz : total = 0
      · simp [hz]
      · rw [Nat.add_mul, ← Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hz)]
        exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left c bound) _)
    simp only [cuts, List.sum_cons, ← Nat.add_assoc]
    exact ⟨⟨by omega, rest⟩, by omega⟩

/-- With a usable recipe, the chosen repeat count is the least possible.
Every joint respects its own capacity and the resulting height is the
smallest one still covering the request at that count. -/
theorem assembly (need floor : Nat) (ps : List Part)
    (can : need ≤ ((expand floor 0 0 ps).map Joint.span).sum ∨
      0 < gain floor Joint.span ps) :
    let n := copies need ((expand floor 0 0 ps).map Joint.span).sum (gain floor Joint.span ps)
    let parts := expand floor n 0 ps
    let span := (parts.map Joint.span).sum
    let caps := parts.map Joint.room
    let amounts := cuts caps.sum (min caps.sum (span - need)) 0 caps
    (∀ k, need ≤ ((expand floor k 0 ps).map Joint.span).sum ↔ n ≤ k) ∧
    Fits amounts caps ∧
    span - amounts.sum = max need (span - caps.sum) := by
  intro n parts span caps amounts
  have least (k : Nat) : need ≤ ((expand floor k 0 ps).map Joint.span).sum ↔ n ≤ k := by
    rw [expanded_sum]
    exact (copies_le _ _ _ _ can).symm
  have enough : need ≤ span := (least n).mpr (Nat.le_refl _)
  obtain ⟨ok, eq⟩ := cuts_spec caps.sum _ 0 caps (Nat.min_le_left _ (span - need))
  have exactSum : amounts.sum = min caps.sum (span - need) := by
    change amounts.sum + _ = _ at eq
    simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero, Nat.zero_add] at eq
    rw [eq]
    by_cases h : caps.sum = 0
    · simp [h]
    · exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)
  exact ⟨least, ok, by omega⟩

end Yulang.MathStretch
