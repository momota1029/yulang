import Fresh.SccGeneralize
import Fresh.CapturedLet

/-!
An enclosing method path contributes a result type and its receiver input
to the ambient environment of the entire recursive block. Its dictionary
is resolved once, even if no member of the inner SCC is subsequently used.
-/
namespace Fresh.RecBlock
open CapturedMethod Associated

structure Enclosing where
  catalog : Deferred.Catalog
  group : Deferred.Group
  query : Deferred.Query
  slot : Nat
  env : List Symbolic

def Enclosing.resolve (e : Enclosing) (ρ : Assignment) (w : Context) :=
  resolveAt e.catalog e.group e.query (w.atInput (ρ e.slot))

def Enclosing.symbols (e : Enclosing) (a : Evidence) :=
  Symbolic.ground (resultType a) :: .param e.slot :: e.env

private def runUsing (prepare : List Symbolic → Option Scheme) (e : Enclosing) (ρ : Assignment)
    (w : Context) (rhs : Witness) (uses : List Use) : Option (Evidence × List Ty) := do
  let a ← e.resolve ρ w
  let s ← prepare (e.symbols a)
  return (a, ← s.run ρ rhs uses)

def Program.runWith (p : Program) (root : Nat) := runUsing (p.generalize root)

def Program.runWithAt (p : Program) (g : Components.Graph) (root : Nat) :=
  runUsing (p.prepareAt g root)

theorem Enclosing.fixed (e : Enclosing) (ρ w a σ) :
    e.resolve (bind (Capture.first (e.symbols a)) ρ σ) w = e.resolve ρ w := by
  have m : e.slot ∈ Capture.captured (e.symbols a) := by
    simp [Capture.captured, symbols, Capture.refs]
  have slot : bind (Capture.first (e.symbols a)) ρ σ e.slot = ρ e.slot :=
    ite_eq_left (Capture.captured_lt m)
  simp only [resolve, slot]

private theorem runUsing_exact (prepare : List Symbolic → Option Scheme) (e : Enclosing) (ρ w a)
    (gs : List Goal) :
    (∃ rhs us ts, runUsing prepare e ρ w rhs us = some (a,ts) ∧
      us.map Prod.fst = gs.map Prod.fst ∧ Capture.Fits ts (gs.map Prod.snd)) ↔
    (∃ plan, Selected e.catalog e.group e.query plan ∧
      Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
    (∃ s, prepare (e.symbols a) = some s ∧ s.Admits ρ gs) := by
  rw [← CapturedMethod.resolve_exact]
  constructor
  · rintro ⟨rhs,us,ts,h,ids,fits⟩
    simp [runUsing, Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,s,hs,run,rfl⟩ := h
    exact ⟨ok,s,hs,rhs,us,ts,run,ids,fits⟩
  · rintro ⟨ok,s,hs,rhs,us,ts,run,ids,fits⟩
    exact ⟨rhs,us,ts,by simp [runUsing, Enclosing.resolve, ok, hs, run],ids,fits⟩

theorem Program.captured_exact (p : Program) (root) (e : Enclosing) (ρ w a)
    (gs : List Goal) :
    (∃ rhs us ts, p.runWith root e ρ w rhs us = some (a,ts) ∧
      us.map Prod.fst = gs.map Prod.fst ∧ Capture.Fits ts (gs.map Prod.snd)) ↔
    (∃ plan, Selected e.catalog e.group e.query plan ∧
      Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
    Union.Valid p.registry p.rules ∧ root ∈ p.names ∧ p.Direct root (e.symbols a) ρ gs := by
  simp only [runWith, runUsing_exact, checked_exact]

/-- Only the dependencies of this component need to be settled. The
    enclosing path and all bodies are still checked on an unused block. -/
theorem Program.captured_early_exact {p : Program} {g : Components.Graph}
    (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root) (e : Enclosing) (ρ w a)
    (gs : List Goal) :
    (∃ rhs us ts, p.runWithAt g root e ρ w rhs us = some (a,ts) ∧
      us.map Prod.fst = gs.map Prod.fst ∧ Capture.Fits ts (gs.map Prod.snd)) ↔
    (∃ plan, Selected e.catalog e.group e.query plan ∧
      Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
    Union.Ready p.registry p.rules g root ∧ root ∈ p.names ∧ p.Direct root (e.symbols a) ρ gs := by
  simp only [runWithAt, runUsing_exact, early_checked_exact base limit]

end Fresh.RecBlock
