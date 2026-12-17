import Yulang.PlanDecision

/-!
Plan::survives for an individual request in Scheme::activate_routes.
Uses and forwards are sets of consumer IDs. Forwards is evaluated for this
particular mark, and is consulted only if the consumer sees the request.
The plan check starts at the mark passed to survives. A separate boundary
check lets us relate that mark to a caller's request with arbitrary weights.
-/
namespace Yulang.PlanSurvival

open PlanDecision (Test Graph Links Route Chain)

/-- Parent, operation and weights, newest boundary first. -/
abbrev Mark := Nat × Nat × List Int

/-- As for Test.consume, none is Glob and some [] is Hidden. -/
abbrev Grant := Option (List Nat)

def allows (grant : Grant) (parent : Nat) : Bool :=
  match grant with
  | none => true
  | some parents => parents.contains parent

def visible (mark : Mark) : Bool := mark.2.2.all (· == 0)

def protect (allowed : Bool) (mark : Mark) : Mark :=
  (mark.1, mark.2.1, (if allowed then 0 else 1) :: mark.2.2)

def release (allowed : Bool) (mark : Mark) : Option Mark :=
  match mark.2.2 with
  | [] => none
  | w :: outer =>
    if w == (if allowed then 0 else 1) then some (mark.1, mark.2.1, outer) else none

def checkBoundary (grant : Grant) (before inside outside : Mark) : Bool :=
  inside == protect (allows grant before.1) before &&
  release (allows grant inside.1) inside == some outside

def pass (mark : Mark) (uses forwards : List Nat) : Test → Bool
  | .copy => true
  | .remove keys => !visible mark || !keys.contains (mark.1, mark.2.1)
  | .consume receiver grant =>
    uses.contains receiver &&
    (!(visible mark && allows grant mark.1) || forwards.contains receiver)

def next (graph : Graph) (mark : Mark) (uses forwards : List Nat) : Nat → List Nat :=
  PlanDecision.nextBy graph (pass mark uses forwards)

def checkGraph (graph : Graph) (order : List Nat) (mark : Mark)
    (uses forwards : List Nat) (survives : Bool) : Bool :=
  PlanDecision.checkSearch graph order (pass mark uses forwards) survives

def checkChain (head : Nat) (links : Links) (mark : Mark)
    (uses forwards : List Nat) (survives : Bool) : Bool :=
  match PlanDecision.follow links head head with
  | none => false
  | some tests => survives == tests.all (pass mark uses forwards)

def Allowed (grant : Grant) (parent : Nat) : Prop :=
  ∀ parents, grant = some parents → parent ∈ parents

def Visible (mark : Mark) : Prop := ∀ w ∈ mark.2.2, w = 0

/-- Removal affects only an exposed request of the matching operation.
Even an opaque request needs the consumer to use its input. -/
def Passes (mark : Mark) (exposed : Prop) (uses forwards : List Nat) : Test → Prop
  | .copy => True
  | .remove keys => exposed → (mark.1, mark.2.1) ∉ keys
  | .consume receiver grant =>
    receiver ∈ uses ∧ (exposed → Allowed grant mark.1 → receiver ∈ forwards)

variable {grant : Grant} {before inside outside mark : Mark} {uses forwards : List Nat}
    {graph : Graph} {order : List Nat} {head : Nat} {links : Links} {survives : Bool}

theorem allows_iff (grant : Grant) (parent : Nat) :
    allows grant parent = true ↔ Allowed grant parent := by
  cases grant <;> simp [allows, Allowed]

theorem visible_iff (mark : Mark) : visible mark = true ↔ Visible mark := by
  simp [visible, Visible]

theorem visible_protect (allowed : Bool) (mark : Mark) :
    Visible (protect allowed mark) ↔ allowed = true ∧ Visible mark := by
  cases allowed <;> simp [Visible, protect]

/-- Successful release removes exactly one matching coordinate. -/
theorem release_iff (allowed : Bool) (inside outside : Mark) :
    release allowed inside = some outside ↔ inside = protect allowed outside := by
  obtain ⟨p, op, ws⟩ := inside
  obtain ⟨p', op', ws'⟩ := outside
  cases ws with
  | nil => simp [release, protect]
  | cons w ws =>
    simp only [release, protect, beq_iff_eq]
    split <;> simp_all [and_assoc, and_comm]

theorem release_protect (allowed : Bool) (mark : Mark) :
    release allowed (protect allowed mark) = some mark :=
  (release_iff _ _ _).mpr rfl

theorem boundary_exact (h : checkBoundary grant before inside outside = true) :
    inside = protect (allows grant before.1) before ∧
    (Visible inside ↔ Allowed grant before.1 ∧ Visible before) ∧ outside = before := by
  simp only [checkBoundary, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨rfl, back⟩ := h
  change release (allows grant before.1) _ = some outside at back
  rw [release_protect] at back
  exact ⟨rfl, by rw [visible_protect, allows_iff], (Option.some.inj back).symm⟩

/-- A round trip can also be checked independently of whether the
activation kept this particular request. -/
theorem boundary_protect (grant : Grant) (before : Mark) :
    checkBoundary grant before (protect (allows grant before.1) before) before = true := by
  simp only [checkBoundary, Bool.and_eq_true_iff, beq_iff_eq]
  exact ⟨trivial, release_protect (allows grant before.1) before⟩

theorem pass_iff (t : Test) :
    pass mark uses forwards t = true ↔ Passes mark (Visible mark) uses forwards t := by
  cases t with
  | copy => exact iff_of_true rfl trivial
  | remove keys =>
    cases vis : visible mark <;> simp [pass, Passes, ← visible_iff, vis]
  | consume receiver grant =>
    cases vis : visible mark <;> cases may : allows grant mark.1 <;>
      simp [pass, Passes, ← visible_iff, ← allows_iff, vis, may]

theorem graph_reaches (h : checkGraph graph order mark uses forwards survives = true) :
    survives = true ↔ ReachCertificate.Reaches (next graph mark uses forwards) [1] 0 :=
  PlanDecision.search_reaches h

theorem graph_exact (h : checkGraph graph order mark uses forwards survives = true) :
    survives = true ↔ ∃ tests, Route graph 0 tests ∧
      ∀ t ∈ tests, Passes mark (Visible mark) uses forwards t := by
  rw [graph_reaches h, next, PlanDecision.route_iff]
  simp only [List.all_eq_true, pass_iff]

theorem chain_exact (h : checkChain head links mark uses forwards survives = true) :
    survives = true ↔ ∃ tests, Chain links head tests ∧
      ∀ t ∈ tests, Passes mark (Visible mark) uses forwards t := by
  unfold checkChain at h
  constructor
  · intro ok
    cases eq : PlanDecision.follow links head head with
    | none => simp [eq] at h
    | some tests =>
      refine ⟨tests, PlanDecision.followed eq, ?_⟩
      simpa [eq, ok, List.all_eq_true, pass_iff] using h
  · rintro ⟨tests, chain, all⟩
    simp only [PlanDecision.follow_of_chain chain head (Nat.le_refl _), beq_iff_eq] at h
    simpa only [h, List.all_eq_true, pass_iff] using all

theorem protected_pass (allowed : Bool) (t : Test) :
    Passes (protect allowed mark) (Visible (protect allowed mark)) uses forwards t ↔
      Passes mark (allowed = true ∧ Visible mark) uses forwards t := by
  rw [visible_protect]
  cases t <;> rfl

theorem graph_boundary (hb : checkBoundary grant before inside outside = true)
    (h : checkGraph graph order inside uses forwards survives = true) :
    outside = before ∧ (survives = true ↔ ∃ tests, Route graph 0 tests ∧
      ∀ t ∈ tests, Passes before (Allowed grant before.1 ∧ Visible before) uses forwards t) := by
  obtain ⟨eq, _, back⟩ := boundary_exact hb
  refine ⟨back, ?_⟩
  simp only [graph_exact h, eq, protected_pass, allows_iff]

theorem chain_boundary (hb : checkBoundary grant before inside outside = true)
    (h : checkChain head links inside uses forwards survives = true) :
    outside = before ∧ (survives = true ↔ ∃ tests, Chain links head tests ∧
      ∀ t ∈ tests, Passes before (Allowed grant before.1 ∧ Visible before) uses forwards t) := by
  obtain ⟨eq, _, back⟩ := boundary_exact hb
  refine ⟨back, ?_⟩
  simp only [chain_exact h, eq, protected_pass, allows_iff]

end Yulang.PlanSurvival
