import Std

/-!
Fix one fact that travels unchanged from suppliers to consumers. A stream
lists all seed and edge occurrences by arrival time. Prefixes include
events at the cutoff. Vertex identities and the meaning of the fact stay
fixed. No deletion, conditional transfer or change of scope is modeled.
The results concern reachability, not scheduling or solver correctness.
-/
namespace Yuami.Arrival

structure Stream (V : Type) where
  seed : V → Nat → Prop
  edge : V → V → Nat → Prop

variable {V : Type} {g : Stream V} {v : V} {k j : Nat} {p : List (V × Nat)}

/-- Record the seed and every subsequent destination with its arrival
time, last hop first. The times need not increase along a path. -/
inductive Path (g : Stream V) (allow : Nat → Prop) : V → List (V × Nat) → Prop where
  | start {x t} : g.seed x t → allow t → Path g allow x [(x, t)]
  | step {x y t xs} : Path g allow x xs → g.edge x y t → allow t →
      Path g allow y ((y, t) :: xs)

abbrev At (g : Stream V) (k : Nat) := Path g (fun t => t ≤ k)
abbrev Final (g : Stream V) := Path g (fun _ => True)

def latest : List (V × Nat) → Nat
  | [] => 0
  | (_, t) :: xs => max t (latest xs)

theorem survives (h : At g k v p) : Final g v p := by
  induction h with
  | start seed _ => exact .start seed trivial
  | step _ edge _ ih => exact .step ih edge trivial

theorem path_iff : At g k v p ↔ Final g v p ∧ latest p ≤ k := by
  constructor
  · intro h
    refine ⟨survives h, ?_⟩
    induction h with
    | start _ early => exact Nat.max_le.mpr ⟨early, Nat.zero_le _⟩
    | step _ _ early ih => exact Nat.max_le.mpr ⟨early, ih⟩
  · rintro ⟨h, bound⟩
    induction h with
    | start seed _ => exact .start seed (Nat.max_le.mp bound).1
    | step _ edge _ ih =>
      obtain ⟨early, rest⟩ := Nat.max_le.mp bound
      exact .step (ih rest) edge early

theorem persists (h : At g k v p) (later : k ≤ j) : At g j v p :=
  path_iff.mpr ⟨survives h, Nat.le_trans (path_iff.mp h).2 later⟩

def Known (g : Stream V) (v : V) (k : Nat) := ∃ p, At g k v p

theorem known_iff : Known g v k ↔ ∃ p, Final g v p ∧ latest p ≤ k :=
  exists_congr fun _ => path_iff

/-- The earliest cutoff is the minimum of the path maxima, even if
cycles give infinitely many finite witnesses. Ties are allowed. -/
theorem first_iff :
    (Known g v k ∧ ∀ j, Known g v j → k ≤ j) ↔
    (∃ p, Final g v p ∧ latest p = k) ∧ (∀ q, Final g v q → k ≤ latest q) := by
  constructor
  · rintro ⟨known, first⟩
    have lower (q) (h : Final g v q) : k ≤ latest q :=
      first _ (known_iff.mpr ⟨q, h, Nat.le_refl _⟩)
    obtain ⟨q, h, bound⟩ := known_iff.mp known
    exact ⟨⟨q, h, Nat.le_antisymm bound (lower q h)⟩, lower⟩
  · rintro ⟨⟨q, h, rfl⟩, lower⟩
    refine ⟨known_iff.mpr ⟨q, h, Nat.le_refl _⟩, ?_⟩
    intro j known
    obtain ⟨r, hr, bound⟩ := known_iff.mp known
    exact Nat.le_trans (lower r hr) bound

private def exampleGraph (keep : Bool) : Stream Bool where
  seed x t := x = false ∧ t = 0
  edge x y t := keep = true ∧ x = false ∧ y = true ∧ t = 1

/-- Rolling back the only edge invalidates the earlier answer. -/
theorem rollback :
    Known (exampleGraph true) true 1 ∧ ¬ ∃ p, Final (exampleGraph false) true p := by
  constructor
  · exact ⟨[(true, 1), (false, 0)],
      .step (.start ⟨rfl, rfl⟩ (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl⟩ (Nat.le_refl _)⟩
  · rintro ⟨_, h⟩
    cases h with
    | start seed _ => cases seed.1
    | step _ edge _ => cases edge.1

#print axioms survives
#print axioms path_iff
#print axioms persists
#print axioms known_iff
#print axioms first_iff
#print axioms rollback
end Yuami.Arrival
