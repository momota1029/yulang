import Yulang.StructuralRead
import Yulang.SccMeasuredRead

/-! Replay a batch of actual Boundary::read returns, grouped by solved
port view. Each call tree sees one immutable name environment. The
measured scalar queries refer to those same source slots. A successful
check yields the original judgment and the fast projection at every
reported signed port, including calls made while reading families. -/
namespace Yulang.UnifiedInference.SccProjection.Structural.Replay

open Region (Lower)

structure Sample where
  scalars : List (Measured.Query × Lower)
  results : List (Key × Ty)

def Sample.entries (s : Sample) := (s.scalars.head?.map fun r => r.1.entries).getD []

def Sample.keys (s : Sample) := s.results.map Prod.fst

private def Sample.leaves (s : Sample) : Lookup :=
  fun i => (s.scalars.find? (fun r => r.1.source == i)).map (fun r => (r.1.result, r.2))

private def earlier (g : View) : List Key → Bool
  | [] => true
  | k :: ks =>
    match rule g k with
    | none => false
    | some r => r.children.all ks.contains && earlier g ks

private def Sample.test (g : View) (s : Sample) : Bool :=
  let memo := evaluate g s.leaves s.keys
  s.scalars.all (fun r => r.1.entries == s.entries) &&
    earlier g s.keys.reverse &&
    s.results.all (fun (k,y) => decide (lookup memo k = some y))

def check (t : Trace) (a : Array Lower) (g : View) (samples : List Sample) : Bool :=
  Measured.checkValues t a (samples.flatMap Sample.scalars) &&
    g.ports.count == t.before.size && samples.all (Sample.test g)

variable {g : View} {t : Trace} {a : Array Lower} {s : Sample}

private theorem planned (ks : List Key) (ok : earlier g ks) : Postorder g ks.reverse := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    rw [earlier] at ok
    cases shape : rule g k with
    | none => simp [shape] at ok
    | some r =>
      rw [shape] at ok
      obtain ⟨covered, done⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.reverse_cons]
      refine (ih done).add ?_
      intro q other c mem
      cases Option.some.inj (shape.symm.trans other)
      exact List.mem_reverse.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp covered c mem))

private theorem leaf_agrees
    (sources : ∀ r ∈ s.scalars, r.1.entries = s.entries)
    (values : ∀ r ∈ s.scalars, ∃ h : Measured.Scalar t a r.1 r.2,
      (r.1.result, r.2) = Region.original t r.1.entries a ⟨r.1.source, h.source⟩)
    (i : Nat) (answer : Answer) (found : s.leaves i = some answer) :
    original t s.entries a i = some answer ∧ fast t s.entries a i = some answer := by
  unfold Sample.leaves at found
  cases entry : s.scalars.find? (fun r => r.1.source == i) with
  | none => simp [entry] at found
  | some r =>
    rw [entry] at found
    cases Option.some.inj found
    have mem := List.mem_of_find?_eq_some entry
    have site : (r.1.source == i) = true :=
      List.find?_some (p := fun r : Measured.Query × Lower => r.1.source == i) entry
    rw [beq_iff_eq] at site
    obtain ⟨checked, old⟩ := values r mem
    rw [← sources r mem, ← site]
    simp only [original, fast, checked.source, ↓reduceDIte, ← old, ← checked.stored, true_and]

/-- Both sides determine exactly the observed tree. No seed assumption
is needed on names registered late. Measured.values has checked their
original reachability wherever the seed theorem did not suffice. -/
structure Exact (t : Trace) (a : Array Lower) (g : View) (s : Sample) : Prop where
  order : Postorder g s.keys
  reference : ∀ p ∈ s.results, ∀ y, Judgment g t s.entries a p.1 y ↔ y = p.2
  projected : ∀ p ∈ s.results,
    lookup (evaluate g (fast t s.entries a) s.keys) p.1 = some p.2

theorem checked {samples : List Sample} (ok : check t a g samples) :
    Local.check t ∧ g.ports.count = t.before.size ∧
      ∀ s ∈ samples, Exact t a g s := by
  obtain ⟨⟨values, count⟩, tests⟩ := (by
    simpa only [check, Bool.and_eq_true_iff, beq_iff_eq] using ok :
      (Measured.checkValues t a (samples.flatMap Sample.scalars) = true ∧
      g.ports.count = t.before.size) ∧ samples.all (Sample.test g) = true)
  obtain ⟨valid, _, _, evidence⟩ := Measured.values values
  refine ⟨valid, count, ?_⟩
  intro s m
  have sample := List.all_eq_true.mp tests s m
  simp only [Sample.test, Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at sample
  obtain ⟨⟨same, order⟩, results⟩ := sample
  have plan : Postorder g s.keys := by simpa using planned _ order
  have leaves := leaf_agrees same (t := t) (a := a)
    (fun r hit => evidence r (List.mem_flatMap.mpr ⟨s, m, hit⟩))
  refine ⟨plan, ?_, ?_⟩
  · intro p hit y
    have observed := sound s.keys (results p hit)
    have typed := observed.mono (fun i b h => (leaves i b h).1)
    exact ⟨fun d => unique d typed, fun eq => eq.symm ▸ typed⟩
  · intro p hit
    have observed := sound s.keys (results p hit)
    exact complete plan (List.mem_map_of_mem hit)
      (observed.mono (fun i b h => (leaves i b h).2))

end Yulang.UnifiedInference.SccProjection.Structural.Replay
