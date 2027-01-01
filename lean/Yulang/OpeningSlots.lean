import Std

/-!
# First-use slots for a polymorphic opening

The compile-time map assigns a dense slot to each sparse name. Every
opening starts with a fresh array, but its instance may already bind names
(including two names for the same port). Work between reads can inspect
all earlier answers, most recent first, and can itself extend the map.
-/
namespace Yulang.OpeningSlots

inductive Request (K W : Type) where
  | read (key : K)
  | work (op : W)

inductive Instruction (K W : Type) where
  | bind (key : K)
  | use (slot : Nat)
  | work (op : W)

structure Machine (K W S V : Type) where
  lookup : S → K → Option V
  intern : S → K → V × S
  work : W → List V → S → S
  hit : ∀ s k v, lookup s k = some v → intern s k = (v, s)
  binds : ∀ s k, lookup (intern s k).2 k = some (intern s k).1
  keeps : ∀ s k j v, lookup s j = some v → lookup (intern s k).2 j = some v
  extendsMap : ∀ op vs s j v, lookup s j = some v → lookup (work op vs s) j = some v

variable {K W S V : Type} (m : Machine K W S V)

/-- All answers in source order, and the entire final state. -/
def direct : List (Request K W) → S → List V → List V × S
  | [], s, vs => (vs.reverse, s)
  | .read k :: rest, s, vs =>
    let (v, t) := m.intern s k
    direct rest t (v :: vs)
  | .work op :: rest, s, vs => direct rest (m.work op vs s) vs

def run : List (Instruction K W) → S → List V → Array V → Option (List V × S)
  | [], s, vs, _ => some (vs.reverse, s)
  | .bind k :: rest, s, vs, slots =>
    let (v, t) := m.intern s k
    run rest t (v :: vs) (slots.push v)
  | .use i :: rest, s, vs, slots => do
    let v ← slots[i]?
    run rest s (v :: vs) slots
  | .work op :: rest, s, vs, slots => run rest (m.work op vs s) vs slots

variable [BEq K] [Hashable K]

def plan : List (Request K W) → Std.HashMap K Nat → List (Instruction K W)
  | [], _ => []
  | .work op :: rest, seen => .work op :: plan rest seen
  | .read k :: rest, seen =>
    match seen[k]? with
    | none => .bind k :: plan rest (seen.insert k seen.size)
    | some i => .use i :: plan rest seen

def compile (p : List (Request K W)) := plan p ∅

private def Agrees (seen : Std.HashMap K Nat) (s : S) (slots : Array V) : Prop :=
  seen.size = slots.size ∧
  ∀ k i, seen[k]? = some i → ∃ v, slots[i]? = some v ∧ m.lookup s k = some v

variable [LawfulBEq K]

private theorem push (seen : Std.HashMap K Nat) (s : S) (slots : Array V)
    (h : Agrees m seen s slots) (k : K) (fresh : seen[k]? = none) :
    Agrees m (seen.insert k seen.size) (m.intern s k).2 (slots.push (m.intern s k).1) := by
  have miss : k ∉ seen := by simp [Std.HashMap.mem_iff_isSome_getElem?, fresh]
  refine ⟨by simp [Std.HashMap.size_insert, miss, h.1], ?_⟩
  intro j i get
  rw [Std.HashMap.getElem?_insert] at get
  split at get
  · next eq =>
      rw [beq_iff_eq] at eq
      subst j
      cases get
      exact ⟨(m.intern s k).1, by rw [h.1, Array.getElem?_push_size], m.binds s k⟩
  · obtain ⟨v, slot, bound⟩ := h.2 j i get
    have lt := (Array.getElem?_eq_some_iff.mp slot).choose
    exact ⟨v, by rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt), slot], m.keeps s k j v bound⟩

private theorem simulate (p : List (Request K W)) (seen : Std.HashMap K Nat)
    (s : S) (vs : List V) (slots : Array V) (h : Agrees m seen s slots) :
    run m (plan p seen) s vs slots = some (direct m p s vs) := by
  induction p generalizing seen s vs slots with
  | nil => rfl
  | cons req rest ih =>
    cases req with
    | work op =>
      simp only [plan, run, direct]
      apply ih
      refine ⟨h.1, fun j i get => ?_⟩
      obtain ⟨v, slot, bound⟩ := h.2 j i get
      exact ⟨v, slot, m.extendsMap op vs s j v bound⟩
    | read k =>
      cases get : seen[k]? with
      | none =>
        simp only [plan, get, run, direct]
        exact ih _ _ _ _ (push m seen s slots h k get)
      | some i =>
        obtain ⟨v, slot, bound⟩ := h.2 k i get
        simp [plan, get, run, direct, slot, m.hit s k v bound, ih _ _ _ _ h]

theorem exact_opening (p : List (Request K W)) (s : S) :
    run m (compile p) s [] #[] = some (direct m p s []) :=
  simulate m p ∅ s [] #[] (by simp [Agrees])

/-- Each bind is one explicit intern call. Work is common to both machines. -/
def calls : List (Instruction K W) → List K
  | [] => []
  | .bind k :: rest => k :: calls rest
  | .use _ :: rest | .work _ :: rest => calls rest

def keys : List (Request K W) → List K
  | [] => []
  | .read k :: rest => k :: keys rest
  | .work _ :: rest => keys rest

private theorem calls_plan (p : List (Request K W)) (seen : Std.HashMap K Nat) :
    calls (plan p seen) = ((keys p).filter (fun k => !seen.contains k)).eraseDups := by
  induction p generalizing seen with
  | nil => rfl
  | cons req rest ih =>
    cases req with
    | work => exact ih seen
    | read k =>
      have test : seen.contains k = seen[k]?.isSome := Std.HashMap.contains_eq_isSome_getElem?
      cases get : seen[k]? with
      | some i => simp [plan, calls, keys, get, test, ih]
      | none =>
        simp [plan, calls, keys, get, test, ih, List.eraseDups_cons, List.filter_filter,
          Std.HashMap.contains_insert, BEq.comm]

/-- Exactly one sparse read per distinct key, in first-occurrence order. -/
theorem calls_compile (p : List (Request K W)) :
    calls (compile p) = (keys p).eraseDups := by
  simp [compile, calls_plan]
  exact congrArg List.eraseDups (List.filter_eq_self.mpr fun _ _ => rfl)

end Yulang.OpeningSlots
