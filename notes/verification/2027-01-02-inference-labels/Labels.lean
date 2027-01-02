import Std

/-!
Local label events for script/flow.rs. A leave records the position of
a future jump patch. Closing a label emits its patches in insertion order
and consumes the exits. PCs are already relative to the instruction
interval. Their validity is a separate check. We model the label IDs
and patch log only. Results of joins, escaped captures, reads of outer
state, fallthrough and instruction semantics are outside this model.
-/
namespace Yuami.Labels

structure Region where
  closed : Bool := false
  repeats : Bool := false
  exits : List Nat := []
  deriving DecidableEq

structure Table where
  labels : List Region := []
  patches : List (Nat × Nat) := []
  deriving DecidableEq

inductive Action where
  | use
  | markLoop
  | leave (site : Nat)
  | close (target : Nat)
  deriving DecidableEq

inductive Event where
  | alloc
  | access (id : Nat) (action : Action)
  deriving DecidableEq

def step (s : Table) : Event → Option Table
  | .alloc => some { s with labels := s.labels ++ [{}] }
  | .access i a => do
    let r ← s.labels[i]?
    if r.closed then none else
      match a with
      | .use => some s
      | .markLoop => some { s with labels := s.labels.set i { r with repeats := true } }
      | .leave pc =>
        some { s with labels := s.labels.set i { r with exits := r.exits ++ [pc] } }
      | .close target =>
        some { labels := s.labels.set i { r with closed := true, exits := [] }
               patches := s.patches ++ r.exits.map (fun pc => (pc, target)) }

def run (s : Table) : List Event → Option Table
  | [] => some s
  | e :: es => (step s e).bind (fun t => run t es)

def shift (base : Nat) : Event → Event
  | .alloc => .alloc
  | .access i a => .access (base + i) a

def prepend (prior : List Region) (s : Table) : Table :=
  { s with labels := prior ++ s.labels }

theorem step_shift (prior : List Region) (s : Table) (e : Event) :
    step (prepend prior s) (shift prior.length e) =
      (step s e).map (prepend prior) := by
  cases e with
  | alloc => simp [step, shift, prepend]
  | access i a =>
    have h : prior.length ≤ prior.length + i := by omega
    simp only [step, shift, prepend, List.getElem?_append_right h, Nat.add_sub_cancel_left]
    cases s.labels[i]? with
    | none => rfl
    | some r =>
      cases a <;> cases hc : r.closed <;>
        simp [hc, List.set_append_right _ _ h, prepend]

-- A shifted trace touches only the fresh suffix. Rejecting a forward
-- reference or a use after close is independent of the old table.
theorem replay (prior : List Region) (s : Table) (es : List Event) :
    run (prepend prior s) (es.map (shift prior.length)) =
      (run s es).map (prepend prior) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, run, step_shift]
    cases step s e with
    | none => rfl
    | some t => exact ih t

-- A position below the base is external even when subtraction in Nat
-- would make it appear to be the first local label.
def save (base : Nat) : List Event → Option (List Event)
  | [] => some []
  | .alloc :: es => (save base es).map (.alloc :: ·)
  | .access i a :: es =>
    if i < base then none else (save base es).map (.access (i - base) a :: ·)

theorem restore (base : Nat) (es saved : List Event) (h : save base es = some saved) :
    saved.map (shift base) = es := by
  induction es generalizing saved with
  | nil =>
    simp [save] at h
    subst saved
    rfl
  | cons e es ih =>
    cases e with
    | alloc =>
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [shift, ih tail ht]
    | access i a =>
      simp only [save] at h
      split at h
      · contradiction
      · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have ge : base ≤ i := by omega
        simp [shift, ih tail ht, Nat.add_sub_of_le ge]

def check (base : Nat) (es : List Event) : Option (List Event × Table) := do
  let saved ← save base es
  let localTable ← run {} saved
  if localTable.labels.all Region.closed then some (saved, localTable) else none

theorem checked (old new : List Region) (es saved : List Event) (t : Table)
    (ok : check old.length es = some (saved, t)) :
    t.labels.all Region.closed = true ∧
    run { labels := old } es = some { t with labels := old ++ t.labels } ∧
    run { labels := new } (saved.map (shift new.length)) =
      some { t with labels := new ++ t.labels } := by
  simp only [check, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨xs, hs, u, hu, h⟩ := ok
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have runAt (prior : List Region) :
        run { labels := prior } (xs.map (shift prior.length)) =
          some { u with labels := prior ++ u.labels } := by
      simpa [prepend, hu] using replay prior {} xs
    rw [← restore old.length es xs hs]
    exact ⟨by assumption, runAt old, runAt new⟩
  · contradiction

private def sample : List Event :=
  [.alloc, .access 2 .markLoop, .access 2 (.leave 7), .alloc,
   .access 2 (.leave 11), .access 3 (.close 13), .access 2 (.close 21)]

example : (check 2 sample).map Prod.snd =
    some { labels := [{ closed := true, repeats := true }, { closed := true }]
           patches := [(7, 21), (11, 21)] } := by decide +kernel

-- A smaller ambient table keeps its own pending jump.
example : ((check 2 sample).bind fun (saved, _) =>
    run { labels := [{ exits := [42] }] } (saved.map (shift 1))) =
    some { labels := [{ exits := [42] }, { closed := true, repeats := true }, { closed := true }]
           patches := [(7, 21), (11, 21)] } := by decide +kernel

example : check 2 [.alloc, .access 1 (.close 3)] = none := by decide +kernel
example : check 2 [.alloc, .access 3 .use] = none := by decide +kernel
example : check 2 [.alloc, .access 2 (.close 3), .access 2 .use] = none := by decide +kernel
example : check 2 [.alloc] = none := by decide +kernel

#print axioms replay
#print axioms restore
#print axioms checked

end Yuami.Labels
