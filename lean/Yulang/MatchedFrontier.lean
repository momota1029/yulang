import Yulang.UpperDelta

/-!
# Upper propagation with a set of pending ports

The list can stand for any enumeration of a bit set. Each pop reads the
current cap. The next schedule can coalesce equal indices, change their
order, and discard pending sinks even when a pop just updated them.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier

open History (Normal NormalState)

/-- No new indices. Every pending sender with an outgoing edge survives. -/
structure Schedule (g : Graph) (old new : List Nat) : Prop where
  subset : ∀ i ∈ new, i ∈ old
  cover : ∀ i ∈ old, next g i ≠ [] → i ∈ new

/-- Reschedule before each pop, including the first, and at termination.
The table is untouched by rescheduling. -/
inductive Run (g : Graph) : State → State → Prop
  | done {a xs} : Schedule g xs [] → Run g ⟨a,xs⟩ ⟨a,[]⟩
  | step {a xs i rest r} : Schedule g xs (i :: rest) →
      Run g (pop g a i rest) r → Run g ⟨a,xs⟩ r

variable {g : Graph} {seed : Nat → Cap} {s r : State} {a : Array Cap} {xs ys : List Nat}

/-- The bit for a sink is immaterial. Other bits record membership,
including any update received while a port was already pending. -/
def frontier (g : Graph) (bits : Nat → Bool) : List Nat :=
  (List.range g.size).filter fun i => bits i && !(next g i).isEmpty

theorem bitset (bits : Nat → Bool)
    (exactBits : ∀ i, i < g.size → next g i ≠ [] → (bits i = true ↔ i ∈ xs)) :
    Schedule g xs (frontier g bits) := by
  have mem (i : Nat) : i ∈ frontier g bits ↔
      i < g.size ∧ bits i = true ∧ next g i ≠ [] := by simp [frontier]
  constructor
  · intro i m
    obtain ⟨hi, set, live⟩ := (mem i).mp m
    exact (exactBits i hi live).mp set
  · intro i m live
    obtain ⟨j, edge⟩ := List.exists_mem_of_ne_nil _ live
    have hi := source_lt edge
    exact (mem i).mpr ⟨hi, (exactBits i hi live).mpr m, live⟩

theorem Schedule.correct (h : Schedule g xs ys) (valid : Correct g seed ⟨a,xs⟩) :
    Correct g seed ⟨a,ys⟩ := by
  refine ⟨valid.size, fun i m => valid.bounded i (h.subset i m),
    valid.justified, valid.own, ?_⟩
  intro i away j edge
  exact valid.sent i (fun m => away (h.cover i m (by rintro e; simp [e] at edge))) j edge

/-- The semantic invariant needs no normalization hypothesis. -/
theorem Run.correct (run : Run g s r) (ok : Bounded g) (ready : Correct g seed s) :
    r.work = [] ∧ Correct g seed r := by
  induction run with
  | done h => exact ⟨rfl, h.correct ready⟩
  | step h _ ih => exact ih ((h.correct ready).advance ok)

private theorem meet_normal {u v : Cap} (hu : Normal u) (hv : Normal v) :
    Normal (meet u v) := by
  cases u <;> cases v
  · exact hu
  · exact hv
  · exact hu
  intro x e
  cases e
  exact normal_meet _ _

private theorem scan_normal {u : Cap} (hu : Normal u) (hs : NormalState s) (js : List Nat) :
    NormalState (scan u s js) := by
  induction js generalizing s with
  | nil => exact hs
  | cons j js ih =>
    apply ih (s := send u s j)
    intro i
    unfold send
    dsimp only
    split
    · exact hs i
    by_cases e : j = i
    · subst j
      by_cases hi : i < s.table.size
      · simpa only [State.read, Array.getElem?_setIfInBounds, hi, ↓reduceIte,
          Option.getD_some] using meet_normal (hs i) hu
      simp [State.read, hi, Normal]
    simpa only [State.read, Array.getElem?_setIfInBounds, e, ↓reduceIte] using hs i

theorem Run.normal (run : Run g s r) (hs : NormalState s) : NormalState r := by
  induction run with
  | done => exact hs
  | @step a xs i rest r _ _ ih =>
    exact ih (scan_normal (s := ⟨a,rest⟩) (hs i) (fun j => hs j) (next g i))

/-- A valid intermediate state may have a sparse initial frontier.
Compare every stored bit as well as the empty final work list. -/
theorem result (ok : Bounded g) (normal : ∀ i, i < g.size → Normal (seed i))
    (ready : Correct g seed s) (hs : NormalState s) (run : Run g s r) :
    r = solve g seed := by
  obtain ⟨done, valid⟩ := run.correct ok ready
  obtain ⟨p,e,cold,_,_⟩ := linear ok (all_low g seed)
  obtain ⟨_,loop,_,_⟩ := (Rust.loop_iff p e).mp cold
  have full := Delta.full ok normal loop
  refine congr (congrArg State.mk ?_) (done.trans full.done.symm)
  apply Array.ext (valid.size.trans full.size.symm)
  intro i hi hi'
  have eq := History.same_cap (run.normal hs i) (full.normal i)
    (fun t => (valid.exact done i t).trans (solve_iff ok seed i t).symm)
  simpa only [State.read, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi',
    Option.getD_some] using eq

theorem solve_eq (ok : Bounded g) (normal : ∀ i, i < g.size → Normal (seed i))
    (run : Run g (initial g seed) r) : r = solve g seed := by
  refine result ok normal (start _ _) ?_ run
  intro i
  by_cases hi : i < g.size
  · rw [initial_read hi]; exact normal i hi
  simp [State.read, initial, hi, Normal]

end Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier
