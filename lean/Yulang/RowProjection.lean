import Yulang.RecursiveRowGraph

/-! Simultaneous projection of symbolic row origins. Traverse backwards
from a result or a test, stopping at the first cut on each path. A shared
walk stops at *all* tests and partitions its answers by origin. -/
namespace Yulang.RecursiveRowGraph.Projection

variable {n : Nat} {Key Slot : Type} (g : Graph n Key Slot)

/-- Structural reachability, before any test is interpreted. -/
inductive From (src : Slot) : Slot → Prop
  | start : From src src
  | step {i j p} : From src i → ⟨.slot i, p, j⟩ ∈ g → From src j

/-- A nonempty segment with no intermediate cuts. Keep the entire
transport program in order, including repeated occurrences on cycles. -/
inductive Segment (cut : Slot → Prop) (pred : Slot) :
    Slot → Program n Key → Prop
  | edge {dst p} : ⟨.slot pred, p, dst⟩ ∈ g → Segment cut pred dst p
  | step {i dst p q} : Segment cut pred i p → ¬ cut i →
      ⟨.slot i, q, dst⟩ ∈ g → Segment cut pred dst (p ++ q)

variable {g} {pred dst src : Slot} {p : Program n Key} {cut : Slot → Prop}

private theorem Segment.reached (h : Segment g cut pred dst p) (path : From g src pred) :
    From g src dst := by
  induction h with
  | edge e => exact .step path e
  | step _ _ e ih => exact .step ih e

private theorem Segment.change (h : Segment g cut pred dst p) (path : From g src pred)
    {other : Slot → Prop} (same : ∀ i, From g src i → (cut i ↔ other i)) :
    Segment g other pred dst p := by
  induction h with
  | edge e => exact .edge e
  | step prev clear e ih =>
    exact .step ih (fun test => clear ((same _ (prev.reached path)).mpr test)) e

variable (g) (input test : Slot → Prop) (out src : Slot)

def individual (i : Slot) : Prop :=
  i = out ∨ i = src ∨ (test i ∧ From g src i)

def shared (i : Slot) : Prop := i = out ∨ input i ∨ test i

/-- Equality of the projected edges for any particular source. Neither
acyclicity nor a unique path is needed. The predecessor is selected
using reachability from the corresponding input. -/
theorem shared_exact (origin : input src) (live : From g src out)
    (independent : ∀ i, input i → ∀ j q, ⟨.slot j, q, i⟩ ∉ g)
    (pred dst : Slot) (p : Program n Key) :
    (individual g test out src pred ∧
      Segment g (individual g test out src) pred dst p) ↔
    (From g src pred ∧ shared input test out pred ∧
      Segment g (shared input test out) pred dst p) := by
  have same : ∀ i, From g src i → (individual g test out src i ↔ shared input test out i) := by
    intro i reached
    have only : input i ↔ i = src := by
      refine ⟨fun hi => ?_, by rintro rfl; exact origin⟩
      cases reached with
      | start => rfl
      | step _ e => exact False.elim (independent _ hi _ _ e)
    simp only [individual, shared, only, reached, and_true]
  constructor
  · rintro ⟨hit, segment⟩
    have path : From g src pred := by
      rcases hit with rfl | rfl | ⟨_, path⟩
      · exact live
      · exact .start
      · exact path
    exact ⟨path, (same _ path).mp hit, segment.change path same⟩
  · rintro ⟨path, hit, segment⟩
    exact ⟨(same _ path).mpr hit, segment.change path fun i h => (same i h).symm⟩

/-- A reverse walk from each call records the first upstream tests
and immediate inputs. Forwarding each input along these shorter links
recovers every consumer that can see it, even on a cycle. -/
inductive Via (g : Graph n Key Slot) (test : Slot → Prop) (src : Slot) : Slot → Prop
  | first {j p} : Segment g test src j p → Via g test src j
  | relay {i j p} : Via g test src i → test i →
      Segment g test i j p → Via g test src j

theorem relay_exact (dst : Slot) :
    From g src dst ↔ dst = src ∨ Via g test src dst := by
  constructor
  · intro path
    induction path with
    | start => exact .inl rfl
    | @step i j p _ edge ih =>
      right
      rcases ih with rfl | via
      · exact .first (.edge edge)
      by_cases hit : test i
      · exact .relay via hit (.edge edge)
      cases via with
      | first segment => exact .first (.step segment hit edge)
      | relay prior cut segment => exact .relay prior cut (.step segment hit edge)
  · rintro (rfl | via)
    · exact .start
    induction via with
    | first segment => exact segment.reached .start
    | relay _ _ segment path => exact segment.reached path

/-- Propagate one bit per site from all seeds together, using only
the nearest-test segments. An input may itself be a test. -/
inductive Live (g : Graph n Key Slot) (input test : Slot → Prop) : Slot → Prop
  | seed {i} : input i → Live g input test i
  | first {i j p} : input i → Segment g test i j p → Live g input test j
  | relay {i j p} : Live g input test i → test i →
      Segment g test i j p → Live g input test j

theorem live_exact (dst : Slot) :
    Live g input test dst ↔ ∃ i, input i ∧ From g i dst := by
  constructor
  · intro alive
    induction alive with
    | seed h => exact ⟨_, h, .start⟩
    | first h seg => exact ⟨_, h, seg.reached .start⟩
    | relay _ _ seg ih =>
      obtain ⟨i, h, reach⟩ := ih
      exact ⟨i, h, seg.reached reach⟩
  · rintro ⟨i, h, reach⟩
    rcases (relay_exact g test i dst).mp reach with rfl | path
    · exact .seed h
    clear reach
    induction path with
    | first seg => exact .first h seg
    | relay _ hit seg ih => exact .relay ih hit seg

/-- Forward enumeration can start at the origin on the compressed
graph. Recover each individual edge without storing the full set of
origins at any cut. -/
theorem forward_exact (origin : input src) (live : From g src out)
    (independent : ∀ i, input i → ∀ j q, ⟨.slot j, q, i⟩ ∉ g)
    (pred dst : Slot) (p : Program n Key) :
    (individual g test out src pred ∧
      Segment g (individual g test out src) pred dst p) ↔
    ((pred = src ∨ Via g (shared input test out) src pred) ∧
      shared input test out pred ∧ Segment g (shared input test out) pred dst p) := by
  rw [shared_exact g input test out src origin live independent pred dst p,
    relay_exact g (shared input test out) src pred]

/-- An entry prefix runs at its own origin. Only entries with the same
suffix index feed the shared continuation. The index can denote an entire
ordered program, including repeated tests on the same boundary. -/
theorem share_suffix [DecidableEq Key] {Index : Type}
    (entries : List (Route n Key Slot × Index))
    (suffix : Index → Program n Key)
    (rows : RecursiveRows.Environment n Key Slot)
    (output : Directed.Occurrence n Key) :
    routesMean (entries.map fun (r, i) =>
      ⟨r.source, r.program ++ suffix i⟩) rows output ↔
    ∃ i mid, (∃ r, (r, i) ∈ entries ∧ r.Accepts rows mid) ∧
      Program.run (suffix i) mid = some output := by
  constructor
  · rintro ⟨route, member, input, source, run⟩
    obtain ⟨⟨r, i⟩, mem, rfl⟩ := List.mem_map.mp member
    change Program.run (r.program ++ suffix i) input = some output at run
    rw [Program.run_append] at run
    cases first : Program.run r.program input with
    | none => simp [first] at run
    | some mid =>
      exact ⟨i, mid, ⟨r, mem, input, source, first⟩, by simpa [first] using run⟩
  · rintro ⟨i, mid, ⟨r, mem, input, source, first⟩, last⟩
    refine ⟨⟨r.source, r.program ++ suffix i⟩, List.mem_map.mpr ⟨(r, i), mem, rfl⟩,
      input, source, ?_⟩
    change Program.run (r.program ++ suffix i) input = some output
    simp [Program.run_append, first, last]

/-- A chain uses 0 for the output. The table stores its tests in
output-to-input order, so table[i] describes the node i+1.
A test includes both the formal receiver and its effective mask. -/
inductive Spells {Test : Type} (table : List (Nat × Test)) : Nat → List Test → Prop
  | done : Spells table 0 []
  | link {i next gate rest} : table[i]? = some (next, gate) →
      Spells table next rest → Spells table (i+1) (gate :: rest)

/-- Traversal of an installed chain for a given operation. The caller
chooses the interpretation of the tests anew at each instantiation. -/
inductive Passes {Test : Type} (table : List (Nat × Test)) (allow : Test → Bool) :
    Nat → Prop
  | done : Passes table allow 0
  | link {i next gate} : table[i]? = some (next, gate) →
      allow gate = true → Passes table allow next → Passes table allow (i+1)

/-- Reusing a suffix preserves the individual path decision, including
when the same test occurs more than once in a path. -/
theorem chain_exact {Test : Type} {table : List (Nat × Test)} {i : Nat}
    {gates : List Test} (path : Spells table i gates) (allow : Test → Bool) :
    Passes table allow i ↔ gates.all allow = true := by
  induction path with
  | done => exact ⟨fun _ => rfl, fun _ => .done⟩
  | link hit _ ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    constructor
    · intro passes
      cases passes with
      | link lookup opened tail =>
        rw [hit] at lookup
        cases Option.some.inj lookup
        exact ⟨opened, ih.mp tail⟩
    · exact fun ⟨opened, tail⟩ => .link hit opened (ih.mpr tail)

end Yulang.RecursiveRowGraph.Projection
