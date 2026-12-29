import Yulang.ReturnedArguments

/-!
# Functions stored on a loop back edge (§3c.1, §3c.6)

A step can keep the old value, replace it, or capture an immutable copy
of it in a fresh closure. The payload can include the current loop index.
A finite table of code sites serves arbitrarily many iterations. It must
cover every prefix, since the traversal can stop and values can escape.

We take the sequence of installations and the bodies associated with the
tags as given. We do not prove that all source loops admit these steps or
that the VM extracts captures and transfers control correctly.
-/
namespace Yulang.ClosureFolds

open Fresh.Effect ReturnedArguments

variable {E F : Type}

/-- A copy of the old packet, not a reference to the mutable location. -/
inductive Packet (E : Type) where
  | leaf (site : Nat) (payload : E)
  | wrap (site : Nat) (payload : E) (previous : Packet E)

inductive Write (E : Type) where
  | keep
  | replace (site : Nat) (payload : E)
  | wrap (site : Nat) (payload : E)

def install (old : Packet E) : Write E → Packet E
  | .keep => old
  | .replace s v => .leaf s v
  | .wrap s v => .wrap s v old

def sites : Packet E → List Nat
  | .leaf s _ => [s]
  | .wrap s _ p => s :: sites p

def emitted : Write E → List Nat
  | .keep => []
  | .replace s _ | .wrap s _ => [s]

abbrev Code (E F : Type) := Nat → E → Option F → F

variable (code : Code E F)

def value : Packet E → F
  | .leaf s v => code s v none
  | .wrap s v p => code s v (some (value p))

def update (old : F) : Write E → F
  | .keep => old
  | .replace s v => code s v none
  | .wrap s v => code s v (some old)

/-- Missing sites are observable even when two bodies yield the same value. -/
def dispatch (table : List Nat) : Packet E → Option F
  | .leaf s v => if s ∈ table then some (code s v none) else none
  | .wrap s v p =>
    if s ∈ table then (dispatch table p).map (fun f => code s v (some f)) else none

theorem executes (table : List Nat) (p : Packet E) :
    dispatch code table p = if (sites p).all (· ∈ table) then some (value code p) else none := by
  induction p with
  | leaf => simp [dispatch, sites, value]
  | wrap s v p ih =>
    by_cases h : s ∈ table <;> simp [dispatch, sites, value, h, ih] <;> split <;> simp

theorem dispatch_iff (table : List Nat) (p : Packet E) :
    dispatch code table p = some (value code p) ↔ sites p ⊆ table := by
  rw [executes]
  simp [List.all_eq_true, List.subset_def]

theorem fold_value (p : Packet E) (ws : List (Write E)) :
    value code (ws.foldl install p) = ws.foldl (update code) (value code p) := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    cases w <;> rfl

def Covers (table : List Nat) (p : Packet E) (ws : List (Write E)) : Prop :=
  ∀ pre post, ws = pre ++ post → sites (pre.foldl install p) ⊆ table

theorem covers_cons (table : List Nat) (p : Packet E) (w : Write E) (ws : List (Write E)) :
    Covers table p (w :: ws) ↔ sites p ⊆ table ∧ Covers table (install p w) ws := by
  constructor
  · intro h
    exact ⟨h [] _ rfl, fun pre post eq => h (w :: pre) post (by simp [eq])⟩
  · rintro ⟨start, rest⟩ pre post eq
    cases pre with
    | nil => exact start
    | cons _ pre =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      exact rest pre post eq

/-- The smallest set serving all saved prefixes, including zero iterations. -/
theorem least (table : List Nat) (p : Packet E) (ws : List (Write E)) :
    Covers table p ws ↔ sites p ++ ws.flatMap emitted ⊆ table := by
  induction ws generalizing p with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil]
    exact ⟨fun h => h [] [] rfl, fun h pre post eq => by cases pre <;> simp_all⟩
  | cons w ws ih =>
    rw [covers_cons, ih]
    cases w <;> simp [install, sites, emitted, List.subset_def] <;> grind

theorem all_prefixes (table : List Nat) (p : Packet E) (ws : List (Write E)) :
    (∀ pre post, ws = pre ++ post →
      dispatch code table (pre.foldl install p) =
        some (pre.foldl (update code) (value code p))) ↔
      sites p ++ ws.flatMap emitted ⊆ table := by
  simp only [← fold_value, dispatch_iff, ← least, Covers]

theorem more_writes (p : Packet E) (before later : List (Write E)) :
    (before ++ later).foldl (update code) (value code p) =
      later.foldl (update code) (value code (before.foldl install p)) := by
  rw [List.foldl_append, fold_value]

/-- Once a snapshot is selected, saturation has exactly the trace of the
strict arguments, followed by the original closure applied to their values. -/
theorem apply_saved {X Y : Type} {n : Nat} (run : Code E (List X → Trace n Y))
    {table : List Nat} {p : Packet E} {ws : List (Write E)}
    (cover : Covers table p ws) {pre post} (split : ws = pre ++ post)
    (size : Nat) (saved : List X) (args : List (Supplier n X))
    (full : saved.length + args.length = size) :
    ∃ f, dispatch run table (pre.foldl install p) = some f ∧
      supply size f saved args =
      ((gather saved args).bind (pre.foldl (update run) (value run p))).bind
        (fun y => .ret (.returned y)) := by
  have h := (all_prefixes run table p ws).mpr ((least ..).mp cover) pre post split
  exact ⟨_, h, saturated size _ saved args full⟩

namespace Replay

def check (initial : List Nat) (arms : List (List Nat)) (table : List Nat) : Bool :=
  (initial ++ arms.flatten).all (· ∈ table) && table.all (· ∈ initial ++ arms.flatten)

theorem exact (initial : List Nat) (arms : List (List Nat)) (table : List Nat) :
    check initial arms table = true ↔
      initial ++ arms.flatten ⊆ table ∧ table ⊆ initial ++ arms.flatten := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.subset_def]

theorem sound {initial : List Nat} {arms : List (List Nat)} {table : List Nat}
    (h : check initial arms table = true)
    (p : Packet E) (ws : List (Write E)) (seed : sites p ⊆ initial)
    (produced : ∀ w ∈ ws, emitted w ⊆ initial ++ arms.flatten) : Covers table p ws := by
  rw [least]
  apply List.Subset.trans _ ((exact ..).mp h).1
  intro s hs
  rcases List.mem_append.mp hs with start | later
  · exact List.mem_append_left _ (seed start)
  · obtain ⟨w, hw, e⟩ := List.mem_flatMap.mp later
    exact produced w hw e

end Replay
end Yulang.ClosureFolds
