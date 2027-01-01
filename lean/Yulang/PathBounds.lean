import Std

/-!
# Internal bounds as queries between external labels

The vertices of the original graph can include the entire call history.
A label can identify a bound, an occurrence, or both. Neither the graph
nor the set of occurrences needs to be finite.
-/
namespace Yulang.PathBounds

universe u v w

inductive Path {V : Type u} (edge : V → V → Prop) (x : V) : V → Prop
  | nil : Path edge x x
  | snoc {y z} : Path edge x y → edge y z → Path edge x z

inductive Point (V : Type u) (L : Type v) (U : Type w)
  | source (a : L)
  | port (x : V)
  | sink (b : U)

variable {V : Type u} {L : Type v} {U : Type w}
  (edge : V → V → Prop) (supply : L → V → Prop) (demand : V → U → Prop)

/-- Sources have no incoming edge. Sinks have no outgoing edge. -/
inductive Closed : Point V L U → Point V L U → Prop
  | enter {a x} : supply a x → Closed (.source a) (.port x)
  | inner {x y} : edge x y → Closed (.port x) (.port y)
  | leave {y b} : demand y b → Closed (.port y) (.sink b)

private def From (a : L) : Point V L U → Prop
  | .source c => a = c
  | .port y => ∃ x, supply a x ∧ Path edge x y
  | .sink b => ∃ x y, supply a x ∧ Path edge x y ∧ demand y b

private theorem unpack {a : L} {p : Point V L U}
    (walk : Path (Closed edge supply demand) (.source a) p) :
    From edge supply demand a p := by
  induction walk with
  | nil => exact rfl
  | snoc _ step ih =>
    cases step with
    | enter start =>
      change a = _ at ih
      subst a
      exact ⟨_, start, .nil⟩
    | inner hop =>
      obtain ⟨x, start, path⟩ := ih
      exact ⟨x, start, .snoc path hop⟩
    | leave stop =>
      obtain ⟨x, start, path⟩ := ih
      exact ⟨x, _, start, path, stop⟩

/-- Fix both labels before choosing the internal occurrences. -/
theorem closed_iff (a : L) (b : U) :
    Path (Closed edge supply demand) (.source a) (.sink b) ↔
      ∃ x y, supply a x ∧ Path edge x y ∧ demand y b := by
  constructor
  · exact unpack edge supply demand
  · rintro ⟨x, y, start, path, stop⟩
    suffices h : Path (Closed edge supply demand) (.source a) (.port y) from
      .snoc h (.leave stop)
    clear stop
    induction path with
    | nil => exact .snoc .nil (.enter start)
    | snoc _ hop ih => exact .snoc ih (.inner hop)

def Compatible (ok : L → U → Prop) : Prop :=
  ∀ a x y b, supply a x → Path edge x y → demand y b → ok a b

theorem compatible_iff (ok : L → U → Prop) :
    Compatible edge supply demand ok ↔
      ∀ a b, Path (Closed edge supply demand) (.source a) (.sink b) → ok a b := by
  constructor
  · intro good a b path
    obtain ⟨x, y, start, walk, stop⟩ := (closed_iff edge supply demand a b).mp path
    exact good a x y b start walk stop
  · intro good a x y b start walk stop
    exact good a b ((closed_iff edge supply demand a b).mpr ⟨x, y, start, walk, stop⟩)

/-- Even an isolated port contributes a path through the empty inner walk. -/
theorem local_conflict (ok : L → U → Prop) {a : L} {b : U} {x : V}
    (start : supply a x) (stop : demand x b) (bad : ¬ok a b) :
    Path (Closed edge supply demand) (.source a) (.sink b) ∧
      ¬Compatible edge supply demand ok := by
  exact ⟨.snoc (.snoc .nil (.enter start)) (.leave stop),
    fun good => bad (good a x x b start .nil stop)⟩

end Yulang.PathBounds
