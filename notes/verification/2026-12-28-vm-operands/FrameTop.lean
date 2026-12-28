import Fresh.EffectStackDeck

/-! The handler stack only publishes nonempty windows. Under this
    invariant, reading its top does not need to scan old windows. -/
namespace Fresh.Effect.Branch.Machine.Seg.Deck
variable {α : Type}

def current (d : Deck α) : Option α :=
  match d.fresh.back? with
  | some a => some a
  | none => match d.old with
    | [] => none
    | w :: _ => if h : 0 < w.size then some (w.last h) else none

theorem current_pop (d : Deck α) (valid : ∀ w ∈ d.old, 0 < w.size) :
    current d = d.pop.map Prod.fst := by
  cases top : d.fresh.back? with
  | some a => simp [current, pop, top]
  | none =>
    cases old : d.old with
    | nil => simp [current, pop, top, old, takeOld]
    | cons w rest =>
      have h := valid w (by simp [old])
      simp [current, pop, top, old, takeOld, h]

theorem current_view (d : Deck α) (valid : ∀ w ∈ d.old, 0 < w.size) :
    current d = d.view.head? := by
  rw [current_pop d valid]
  have view := pop_view d
  cases p : d.pop with
  | none =>
    rw [p] at view
    simp [show d.view = [] from view]
  | some pair =>
    obtain ⟨a,t⟩ := pair
    rw [p] at view
    simp [show d.view = a :: t.view from view]

#print axioms current_view
end Fresh.Effect.Branch.Machine.Seg.Deck
