import Yulang.ElementsWave

/-!
# Support of the ordered scalar pass

Only changes to the local lower need a mark. The marks are not part of
the result. Empty entry tables and declarations give independent ways
to avoid even constructing a component summary.
-/
namespace Yulang.UnifiedInference.ElementSupport

open SccProjection ElementsWave
open SccProjection.Region (Lower visit)
open AssociatedBounds (atom)

variable {w : Wave} {live : Lowers} {bits : Seen} {i : Nat}

/-- A declaration may make the missing-method oracle unnecessary,
including after an earlier write has supplied a new scalar. -/
theorem unchecked (q : Site) (off : q.check = false) (f : Facts) (b m : Bool) :
    observe {f with missing := m} q.check b = observe f q.check b ∧
    provisional q {f with missing := m} b = provisional q f b := by
  simp [off, observe, provisional]

/-- A pass can leave every request in place without inspecting any
edges, annotations or negative positions. Only vertices inside the
graph are required to have empty lower and missing-method tables. -/
theorem empty_pass (ok : Bounded w.graph)
    (empty : ∀ j, j < w.graph.size → w.lower j = Lower.empty)
    (absent : ∀ j, j < w.graph.size → w.missing j = false)
    (qs : List Site) (inside : ∀ q ∈ qs, q.source < w.graph.size) :
    run (linearRead w) supply w.lower qs =
      (qs.map fun q => (linearRead w w.lower q, Action.keep), w.lower) := by
  apply silent
  intro q h
  have sub (j) (hj : j ∈ visit w.graph q.source) : j < w.graph.size :=
    (((Region.correct ok (inside q h)).exact j).mp hj).lt ok (inside q h)
  have lo : (initial w q.source).lower = Lower.empty := by
    apply (ReceiverCone.empty_iff _).mpr
    intro t ht
    obtain ⟨j,hj,hit⟩ := (ReceiverCone.scan_tags _ _ _).mp ht
    exact (ReceiverCone.empty_iff _).mp (empty _ (sub j hj)) t hit
  have miss : (initial w q.source).missing = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    obtain ⟨j,hj,hit⟩ := List.any_eq_true.mp hm
    simp [absent _ (sub j hj)] at hit
  cases hk : q.keyed <;> simp [provisional, lo, miss, overlay, choose, hk, Lower.empty, range]

def write (w : Wave) (push : Push) (state : Lowers × Seen) (i : Nat) : Lowers × Seen :=
  if state.1 i = (state.1 i).join (atom .int) then state else update w push state i

theorem step (h : Correspond w live bits) {push : Push} (prop : Propagates w.graph push)
    (inside : i < w.graph.size) (input : w.input i = true) :
    let next := write w push (live,bits) i
    next.1 = supply live i ∧ Correspond w next.1 next.2 := by
  unfold write
  split
  · rename_i same
    refine ⟨?_,h⟩
    funext j
    by_cases eq : j = i
    · subst j
      simpa [supply] using same
    · simp [supply, eq]
  · exact ⟨rfl, h.write prop inside input⟩

/-- The history witness need only record effective changes. It need not
even be constructed after the final request, since the result discards
the marks. -/
theorem exact_trace (ok : Bounded w.graph) {push : Push} (prop : Propagates w.graph push)
    {table : Nat → Facts} (h : Correspond w live bits) (qs : List Site)
    (valid : ∀ q ∈ qs, q.Valid w) (cache : ∀ q ∈ qs, table q.source = initial w q.source) :
    let out := run (cachedRead table) (write w push) (live,bits) qs
    (out.1,out.2.1) = run (linearRead w) supply live qs := by
  induction qs generalizing live bits with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨⟨inside,item,member⟩,others⟩ := List.forall_mem_cons.mp valid
    obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp cache
    simp only [run, h.read ok q inside eq]
    cases action : choose q (linearRead w live q) with
    | reject | shapeFailure => rfl
    | keep => rw [← ih h others rest]
    | supplyInt =>
      obtain ⟨same,next⟩ := step h prop item member
      rw [← same, ← ih next others rest]

end Yulang.UnifiedInference.ElementSupport
