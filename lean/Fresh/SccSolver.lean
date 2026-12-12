import Fresh.SccCapture
import Fresh.BlockSolver

/-!
Solve after method discovery, either for an already settled component
or in batch. No recursive signatures or nested witnesses are inputs.
-/
namespace Fresh.RecBlock.Program
open Components CapturedMethod Associated

def inferScc (p : Program) (root : Nat) (Δ : List Symbolic) (ρ : Assignment) :=
  (p.resolved root).bind fun ms => inferBlock Δ ms ρ

def inferSccAt (p : Program) (g : Graph) (root : Nat) (Δ : List Symbolic) (ρ : Assignment) :=
  (p.readyAt g root).bind fun ms => inferBlock Δ ms ρ

def answer (p : Program) (root : Nat) (Δ : List Symbolic) (ρ : Assignment) (qs : List Request) :=
  (p.resolved root).bind fun ms => realize Δ ms ρ qs

def answerAt (p : Program) (g : Graph) (root : Nat)
    (Δ : List Symbolic) (ρ : Assignment) (qs : List Request) :=
  (p.readyAt g root).bind fun ms => realize Δ ms ρ qs

theorem infer_scc_exact (p : Program) (root Δ ρ s) :
    p.inferScc root Δ ρ = some s ↔
      p.generalize root Δ = some s ∧ ∃ σ, Typed Δ (p.members p.finalGraph root) ρ σ := by
  simp only [inferScc, Option.bind_eq_some_iff, resolved_exact, infer_block_exact,
    generalize_exact, and_assoc, exists_and_left, exists_eq_left]
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

theorem scc_principal (p : Program) (root Δ ρ gs) :
    (∃ s, p.inferScc root Δ ρ = some s ∧ s.Admits ρ gs) ↔
      Union.Valid p.registry p.rules ∧ root ∈ p.names ∧ p.Direct root Δ ρ gs := by
  simp only [infer_scc_exact, generalize_exact, and_assoc, exists_and_left, exists_eq_left,
    let_exact, Direct, and_self_left]

theorem scc_rejection (p : Program) (root Δ ρ) :
    p.inferScc root Δ ρ = none ↔ ¬ (Union.Valid p.registry p.rules ∧ root ∈ p.names ∧
      ∃ σ, Typed Δ (p.members p.finalGraph root) ρ σ) := by
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp only [infer_scc_exact, generalize_exact, and_assoc, exists_and_left, exists_eq_left]

theorem answer_exact (p : Program) (root Δ ρ qs) :
    (∃ ts, p.answer root Δ ρ qs = some ts) ↔
      Union.Valid p.registry p.rules ∧ root ∈ p.names ∧ p.Direct root Δ ρ (qs.map goal) := by
  simp only [answer, Option.bind_eq_some_iff, resolved_exact, and_assoc, exists_and_left,
    exists_eq_left, realize_exact, let_exact, Direct]

/-- Replay the actual output of automatic inference in the previous,
    explicit-witness checker. This also preserves the order of uses. -/
theorem answer_checked {p : Program} {root Δ ρ qs ts}
    (ok : p.answer root Δ ρ qs = some ts) :
    ∃ s rhs us, p.inferScc root Δ ρ = some s ∧ s.run ρ rhs us = some ts ∧
      us.map Prod.fst = qs.map Prod.fst ∧ Capture.Fits ts (qs.map (fun q => q.2.ty)) := by
  obtain ⟨ms,hm,yes⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rhs,us,run,ids,fits⟩ := replay yes
  have sat := ((let_exact Δ ms ρ _).mp ((realize_exact _ _ _ _).mp ⟨ts,yes⟩)).1
  exact ⟨_,rhs,us,Option.bind_eq_some_iff.mpr
    ⟨ms,hm,(infer_block_exact _ _ _ _).mpr ⟨sat,rfl⟩⟩,run,ids,fits⟩

variable {p : Program} {g h : Graph} {root : Nat}

theorem ready_at_exact (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root ms) :
    p.readyAt g root = some ms ↔ Union.Ready p.registry p.rules g root ∧
      root ∈ p.names ∧ ms = p.members p.finalGraph root := by
  by_cases ok : Union.canClose p.registry p.rules g root = true <;>
    rw [Union.canClose_exact] at ok
  · have eq := members_fixed base ok limit (fun _ mem => mem)
    simp [readyAt, Union.canClose_exact, ok, eq, eq_comm (a := ms)]
  · simp [readyAt, Union.canClose_exact, ok]

theorem early_principal (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root Δ ρ gs) :
    (∃ s, p.inferSccAt g root Δ ρ = some s ∧ s.Admits ρ gs) ↔
      Union.Ready p.registry p.rules g root ∧ root ∈ p.names ∧ p.Direct root Δ ρ gs := by
  simp only [inferSccAt, Option.bind_eq_some_iff, ready_at_exact base limit,
    infer_block_exact, and_assoc, exists_and_left, exists_eq_left, let_exact, Direct,
    and_self_left]

theorem answer_at_exact (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph) (root Δ ρ qs) :
    (∃ ts, p.answerAt g root Δ ρ qs = some ts) ↔ Union.Ready p.registry p.rules g root ∧
      root ∈ p.names ∧ p.Direct root Δ ρ (qs.map goal) := by
  simp only [answerAt, Option.bind_eq_some_iff, ready_at_exact base limit, and_assoc,
    exists_and_left, exists_eq_left, realize_exact, let_exact, Direct]

theorem solved_stable (base : p.start ⊆ g) (ok : Union.Ready p.registry p.rules g root)
    (grow : g ⊆ h) (limit : h ⊆ p.finalGraph) (Δ ρ qs) :
    p.inferSccAt h root Δ ρ = p.inferSccAt g root Δ ρ ∧
    p.answerAt h root Δ ρ qs = p.answerAt g root Δ ρ qs := by
  have eq : p.readyAt h root = p.readyAt g root := by
    simp [readyAt, Union.canClose_exact, ok, Union.stays_ready base ok grow limit,
      members_fixed base ok grow limit]
  simp only [inferSccAt,answerAt,eq,and_self]

private def withEvidence (solve : List Symbolic → Option (List Ty)) (e : Enclosing)
    (ρ : Assignment) (w : Context) : Option (Evidence × List Ty) := do
  let a ← e.resolve ρ w
  return (a, ← solve (e.symbols a))

def answerWith (p : Program) (root : Nat) (e : Enclosing) (ρ : Assignment)
    (w : Context) (qs : List Request) :=
  withEvidence (fun Δ => p.answer root Δ ρ qs) e ρ w

def answerWithAt (p : Program) (g : Graph) (root : Nat) (e : Enclosing) (ρ : Assignment)
    (w : Context) (qs : List Request) :=
  withEvidence (fun Δ => p.answerAt g root Δ ρ qs) e ρ w

private theorem withEvidence_exact (solve) (e : Enclosing) (ρ w a) :
    (∃ ts, withEvidence solve e ρ w = some (a,ts)) ↔
      (∃ plan, Selected e.catalog e.group e.query plan ∧
        Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
      ∃ ts, solve (e.symbols a) = some ts := by
  rw [← CapturedMethod.resolve_exact]
  simp [withEvidence,Enclosing.resolve,Option.bind_eq_some_iff]

theorem answer_with_exact (p : Program) (root) (e : Enclosing) (ρ w qs a) :
    (∃ ts, p.answerWith root e ρ w qs = some (a,ts)) ↔
      (∃ plan, Selected e.catalog e.group e.query plan ∧
        Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
      Union.Valid p.registry p.rules ∧ root ∈ p.names ∧ p.Direct root (e.symbols a) ρ (qs.map goal) := by
  simp only [answerWith,withEvidence_exact,answer_exact]

theorem answer_with_at_exact (base : p.start ⊆ g) (limit : g ⊆ p.finalGraph)
    (root) (e : Enclosing) (ρ w qs a) :
    (∃ ts, p.answerWithAt g root e ρ w qs = some (a,ts)) ↔
      (∃ plan, Selected e.catalog e.group e.query plan ∧
        Served e.catalog e.query.last (w.atInput (ρ e.slot)) plan a) ∧
      Union.Ready p.registry p.rules g root ∧ root ∈ p.names ∧
        p.Direct root (e.symbols a) ρ (qs.map goal) := by
  simp only [answerWithAt,withEvidence_exact,answer_at_exact base limit]

end Fresh.RecBlock.Program
