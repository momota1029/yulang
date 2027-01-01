import Std

/-!
# Occurs check on constructor slots

The equation classes used for alignment are independent of directional
value, row and scalar bounds. Parents may move as equations arrive. At
a root, only a known head needs a slot. A free class can be the target
of a child edge but cannot continue a walk.
-/
namespace Yulang.UnifiedInference.ConstructorCycles

inductive Cell where
  | free
  | link (parent : Nat)
  | root (slot : Nat)

def Cell.fits (h : Nat) : Cell → Prop
  | .free => 0 < h
  | .link p => p < h
  | .root i => i+1 < h

def encode (h : Nat) : Cell → Nat
  | .free => 0
  | .link p => h+p
  | .root i => i+1

def decode (h n : Nat) : Cell :=
  if h ≤ n then .link (n-h) else if n = 0 then .free else .root (n-1)

theorem tag {h : Nat} {c : Cell} (ok : c.fits h) :
    decode h (encode h c) = c ∧ encode h c < 2*h := by
  cases c with
  | free => simp [Cell.fits] at ok; simp [decode, encode, ok, Nat.ne_of_gt ok]
  | link p => simp [Cell.fits] at ok; simp [decode, encode]; omega
  | root i => simp [Cell.fits] at ok; simp [decode, encode, Nat.not_le.mpr ok]; omega

abbrev Slots := Nat → Option Nat

def Unique (s : Slots) := ∀ x y i, s x = some i → s y = some i → x = y

/-- Combining two roots reuses one slot. If both have heads their
constructor compatibility and child equations are checked separately. -/
def merge (s : Slots) (x y : Nat) : Slots :=
  fun z => if z = y then none else if z = x then s x <|> s y else s z

theorem origin {s : Slots} {x y z i : Nat} (h : merge s x y z = some i) :
    ∃ w, s w = some i ∧ z = (if w = y then x else w) := by
  unfold merge at h
  split at h
  · contradiction
  · rename_i ne
    split at h
    · rename_i eq
      subst z
      cases a : s x with
      | none => exact ⟨y, by simpa [a] using h, by simp⟩
      | some v => exact ⟨x, by simpa [a] using h, by simp⟩
    · exact ⟨z, h, by simp [ne]⟩

theorem unique {s : Slots} (u : Unique s) (x y : Nat) : Unique (merge s x y) := by
  intro p q i a b
  obtain ⟨j, hj, rfl⟩ := origin a
  obtain ⟨k, hk, rfl⟩ := origin b
  rw [u j k i hj hk]

abbrev Edges := Nat → Nat → Prop

inductive Walk (e : Edges) : Edges where
  | single {x y} : e x y → Walk e x y
  | step {x y z} : e x y → Walk e y z → Walk e x z

def Loop (e : Edges) := ∃ x, Walk e x x

def sparse (s : Slots) (e : Edges) : Edges :=
  fun i j => ∃ x y, s x = some i ∧ s y = some j ∧ e x y

variable {s : Slots} {e f : Edges}

/-- Before the last wave we need only class identities. No intermediate
cycle can disappear if every child equation survives modulo merging. -/
theorem later (q : Nat → Nat) (keep : ∀ x y, e x y → f (q x) (q y)) :
    Loop e → Loop f := by
  suffices ∀ {x y}, Walk e x y → Walk f (q x) (q y) by
    rintro ⟨x,h⟩
    exact ⟨q x, this h⟩
  intro x y h
  induction h with
  | single h => exact .single (keep _ _ h)
  | step h _ ih => exact .step (keep _ _ h) ih

def Covered (s : Slots) (e : Edges) := ∀ x y, e x y → ∃ i, s x = some i

theorem start (c : Covered s e) {x y} (h : Walk e x y) : ∃ i, s x = some i := by
  cases h with
  | single a | step a _ => exact c _ _ a

theorem project (c : Covered s e) {x y} (h : Walk e x y) {i j}
    (a : s x = some i) (b : s y = some j) : Walk (sparse s e) i j := by
  induction h generalizing i with
  | single h => exact .single ⟨_, _, a, b, h⟩
  | step h w ih =>
    obtain ⟨k,hk⟩ := start c w
    exact .step ⟨_, _, a, hk, h⟩ (ih hk b)

theorem lift (u : Unique s) {i j} (h : Walk (sparse s e) i j) :
    ∃ x y, s x = some i ∧ s y = some j ∧ Walk e x y := by
  induction h with
  | single h =>
    obtain ⟨x,y,a,b,g⟩ := h
    exact ⟨x,y,a,b,.single g⟩
  | step h _ ih =>
    obtain ⟨x,y,a,b,g⟩ := h
    obtain ⟨w,z,d,f,r⟩ := ih
    cases u _ _ _ b d
    exact ⟨x,z,a,f,.step g r⟩

theorem exact_iff (u : Unique s) (c : Covered s e) :
    Loop (sparse s e) ↔ Loop e := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,y,a,b,w⟩ := lift u h
    cases u _ _ _ a b
    exact ⟨x,w⟩
  · rintro ⟨x,h⟩
    obtain ⟨i,a⟩ := start c h
    exact ⟨i,project c h a a⟩

/-- A prefix of the constructor table is already a strict ranking.
    There is no ordering requirement on the remaining children. -/
def Ranked (e : Edges) (k : Nat) := ∀ ⦃x y⦄, e x y → x < k → y < x

def residual (e : Edges) (k : Nat) : Edges :=
  fun x y => k ≤ x ∧ k ≤ y ∧ e x y

variable {k x y : Nat}

theorem Ranked.descend (r : Ranked e k) (w : Walk e x y) (hx : x < k) : y < x := by
  induction w with
  | single a => exact r a hx
  | step a _ ih =>
    have h := r a hx
    exact Nat.lt_trans (ih (Nat.lt_trans h hx)) h

theorem Ranked.remains (r : Ranked e k) (w : Walk e x y) (hy : k ≤ y) :
    k ≤ x ∧ Walk (residual e k) x y := by
  induction w with
  | single a =>
    have hx := Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge hy (Nat.lt_trans (r a h) h))
    exact ⟨hx, .single ⟨hx, hy, a⟩⟩
  | step a _ ih =>
    obtain ⟨hz, rest⟩ := ih hy
    have hx := Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge hz (Nat.lt_trans (r a h) h))
    exact ⟨hx, .step ⟨hx, hz, a⟩ rest⟩

theorem Ranked.exact (r : Ranked e k) : Loop (residual e k) ↔ Loop e := by
  constructor
  · exact later id fun _ _ a => a.2.2
  · rintro ⟨i, w⟩
    have hi : k ≤ i := Nat.le_of_not_lt (fun h => Nat.lt_irrefl i (r.descend w h))
    exact ⟨i, (r.remains w hi).2⟩

end Yulang.UnifiedInference.ConstructorCycles
