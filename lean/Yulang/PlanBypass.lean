import Yulang.PlanReplay

/-!
A concrete emission can reach the result directly and also flow through
a consumer which defers its input. Preserve the projected plan and add
a direct edge at the output when needed. The bypass observation itself
is supplied separately from this check.
-/
namespace Yulang.PlanBypass

open PlanDecision (Graph Test Route nextBy)
open ReachCertificate (Reaches)

private def equal : Test → Test → Bool
  | .copy, .copy => true
  | .remove a, .remove b => a == b
  | .consume r a, .consume s b => r == s && a == b
  | _, _ => false

local instance : BEq Test := ⟨equal⟩
local instance : LawfulBEq Test where
  rfl := by intro a; change equal a a = true; cases a <;> simp [equal]
  eq_of_beq := by
    intro a b
    change equal a b = true → a = b
    cases a <;> cases b <;> simp [equal]

def incoming (direct : Bool) (xs : List Nat) : List Nat :=
  if direct && !xs.contains 0 then xs ++ [0] else xs

/-- Output 1 occupies offset 0. Keep the order and multiplicity of all
old inputs, including repeated occurrences of 0 from distinct sources. -/
def check (direct : Bool) (before after : Graph) : Bool :=
  match before with
  | (xs, .copy) :: rest => after == (incoming direct xs, .copy) :: rest
  | _ => false

variable {direct : Bool} {before after : Graph} {i j : Nat} {t : Test} {ts : List Test}

theorem exact_of_check (h : check direct before after = true) :
    ∃ xs rest, before = (xs, .copy) :: rest ∧
      after = (incoming direct xs, .copy) :: rest := by
  unfold check at h
  split at h
  · exact ⟨_, _, rfl, beq_iff_eq.mp h⟩
  · contradiction

theorem unchanged (h : check direct before after = true)
    (skip : direct = false ∨ ∃ xs, before[0]? = some (xs, .copy) ∧ 0 ∈ xs) :
    after = before := by
  obtain ⟨xs, rest, rfl, rfl⟩ := exact_of_check h
  rcases skip with off | ⟨_, eq, mem⟩
  · simp [incoming, off]
  · cases eq
    simp [incoming, mem]

theorem preserved (h : check direct before after = true) :
    after.tail = before.tail ∧ after.map Prod.snd = before.map Prod.snd ∧
    after.length = before.length := by
  obtain ⟨xs, rest, rfl, rfl⟩ := exact_of_check h
  exact ⟨rfl, rfl, rfl⟩

theorem mem_incoming (direct : Bool) (xs : List Nat) (j : Nat) :
    j ∈ incoming direct xs ↔ j ∈ xs ∨ (direct = true ∧ j = 0) := by
  cases direct with
  | false => simp [incoming]
  | true =>
    by_cases old : 0 ∈ xs
    · simp [incoming, old]
      exact fun eq => eq.symm ▸ old
    · simp [incoming, old]

/-- An edge out of node i+1 carries its test. All tests on old edges
are unchanged, even in the presence of cycles through the output. -/
def Edge (g : Graph) (i j : Nat) (t : Test) : Prop :=
  ∃ xs, g[i]? = some (xs, t) ∧ j ∈ xs

theorem edge_iff (h : check direct before after = true) (i j : Nat) (t : Test) :
    Edge after i j t ↔ Edge before i j t ∨
      (direct = true ∧ i = 0 ∧ j = 0 ∧ t = .copy) := by
  obtain ⟨xs, rest, rfl, rfl⟩ := exact_of_check h
  cases i with
  | zero =>
    cases t <;> simp [Edge, mem_incoming]
  | succ i => simp [Edge]

theorem route_kept (h : check direct before after = true) (r : Route before i ts) :
    Route after i ts := by
  induction r with
  | output => exact .output
  | step _ atNode mem ih =>
    obtain ⟨xs, entry, edge⟩ := (edge_iff h _ _ _).mpr (.inl ⟨_, atNode, mem⟩)
    exact .step ih entry edge

/-- A new route can loop back to the output before taking the direct edge.
The last departure from that output must be a Copy and leads to input 0. -/
theorem routes (h : check direct before after = true) (i : Nat) (ts : List Test) :
    Route after i ts ↔ Route before i ts ∨
      (direct = true ∧ i = 0 ∧ ∃ suffix, Route before 1 suffix ∧ ts = .copy :: suffix) := by
  constructor
  · intro r
    induction r with
    | output => exact .inl .output
    | @step n xs t j suffix _ atNode mem ih =>
      have old := ih.resolve_right (fun hit => Nat.succ_ne_zero n hit.2.1)
      rcases (edge_iff h n j t).mp ⟨xs, atNode, mem⟩ with ⟨_, entry, edge⟩ | ⟨d, rfl, rfl, rfl⟩
      · exact .inl (.step old entry edge)
      · exact .inr ⟨d, rfl, suffix, old, rfl⟩
  · rintro (r | ⟨d, rfl, suffix, r, rfl⟩)
    · exact route_kept h r
    · obtain ⟨_, entry, edge⟩ := (edge_iff h 0 0 .copy).mpr (.inr ⟨d, rfl, rfl, rfl⟩)
      exact .step (route_kept h r) entry edge

theorem reaches_at (h : check direct before after = true) (accept : Test → Bool) (i : Nat) :
    Reaches (nextBy after accept) [1] i ↔
      (i = 0 ∧ direct = true ∧ accept .copy = true) ∨ Reaches (nextBy before accept) [1] i := by
  rw [PlanDecision.route_iff, PlanDecision.route_iff]
  constructor
  · rintro ⟨ts, route, ok⟩
    rcases (routes h i ts).mp route with old | ⟨d, atZero, _, _, rfl⟩
    · exact .inr ⟨ts, old, ok⟩
    · exact .inl ⟨atZero, d, (List.all_eq_true.mp ok _ (by simp))⟩
  · rintro (⟨rfl, d, copy⟩ | ⟨ts, old, ok⟩)
    · exact ⟨[.copy], (routes h 0 _).mpr (.inr ⟨d, rfl, [], .output, rfl⟩), by simp [copy]⟩
    · exact ⟨ts, route_kept h old, ok⟩

theorem reaches_iff (h : check direct before after = true)
    (accept : Test → Bool) (copy : accept .copy = true) :
    Reaches (nextBy after accept) [1] 0 ↔
      direct = true ∨ Reaches (nextBy before accept) [1] 0 := by
  simp only [reaches_at h, copy, and_true, true_and]

variable {s : PlanReplay.Source} {a : PlanReplay.Projected}

/-- The new immediate edge has no effect on the receiver, permission or
removal keys selected for each cut. -/
theorem transfer (p : PlanReplay.check s (some a) = true)
    (h : check direct a.graph after = true) (i : Nat) (t : Test) :
    (∃ n : Nat, a.cuts[n]? = some i ∧ (after.map Prod.snd)[n + 1]? = some t) ↔
      PlanSelection.Selected s.candidates s.mask s.sources s.to i t := by
  rw [(preserved h).2.1]
  exact PlanReplay.transfer p i t

theorem paths (p : PlanReplay.check s (some a) = true)
    (h : check direct a.graph after = true) (accept : Test → Bool) (copy : accept .copy = true) :
    Reaches (nextBy after accept) [1] 0 ↔ direct = true ∨ PlanReplay.Path s a accept := by
  rw [reaches_iff h accept copy, PlanReplay.paths p]

theorem activation {order uses forwards : List Nat} {m : PlanSurvival.Mark} {survives : Bool}
    (p : PlanReplay.check s (some a) = true) (h : check direct a.graph after = true)
    (d : PlanSurvival.checkGraph after order m uses forwards survives = true) :
    survives = true ↔ direct = true ∨ PlanReplay.Path s a (PlanSurvival.pass m uses forwards) :=
  (PlanSurvival.graph_reaches d).trans (paths p h _ rfl)

end Yulang.PlanBypass
