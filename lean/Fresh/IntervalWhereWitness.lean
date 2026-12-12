import Fresh.IntervalWhereAnalysis

/-! A registry-wide decision. If any input diverges, one constructor
    with any payload already suffices to exhibit divergence. -/
namespace Fresh.Interval.Where

namespace Stack

def badHead (s : System) := s.heads.find? (fun f => loops s (single f))

theorem all_done {s} (ok : badHead s = none) (g) : Done s g := by
  obtain ⟨q,w⟩ := g
  induction w generalizing q with
  | nil => exact ⟨1,trivial⟩
  | cons f fs ih =>
    by_cases m : (q,f) ∈ s.heads
    · have h := List.find?_eq_none.mp ok (q,f) m
      obtain ⟨n,stop⟩ := (stops _ _).mp (Bool.eq_false_iff.mpr h)
      apply Ends.append (g := single (q,f)) fs
      exact ⟨n,stop.mono (Nat.le_refl _) (fun i _ => ih i)⟩
    · exact Ends.step (by simp [System.rules,m])

theorem badHead_exact (s) : badHead s = none ↔ ∀ g, ¬ Infinite s g := by
  constructor
  · exact fun ok g => (all_done ok g).finite
  · intro all
    apply List.find?_eq_none.mpr
    exact fun f _ h => all _ ((loops_exact _ _).mp h)

end Stack

namespace Prefix.Program
open Stack (Frame single)

def witness (p : Program) (u : Named.Value) : Option Goal :=
  (Stack.badHead p.system).map fun f => embed u (single f)

theorem witness_sound {p : Program} {u g} (h : p.witness u = some g) :
    p.registry.Infinite g := by
  obtain ⟨f,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Stack.badHead at hit
  have bad := List.find?_some hit
  obtain ⟨path,start,steps⟩ := (Stack.loops_exact _ _).mp bad
  exact ⟨fun n => embed u (path n),congrArg (embed u) start,fun n => embed_edge (steps n) u⟩

theorem witness_exact (p : Program) (u) :
    p.witness u = none ↔ ∀ g, ¬ p.registry.Infinite g := by
  constructor
  · intro ok g
    have clear : Stack.badHead p.system = none := by simpa [witness] using ok
    rintro ⟨path,h,steps⟩
    exact (Stack.badHead_exact _).mp clear (encode g)
      ⟨fun n => encode (path n),congrArg encode h,fun n => encode_edge (steps n)⟩
  · intro all
    cases e : p.witness u with
    | none => rfl
    | some g => exact False.elim (all _ (witness_sound e))

end Prefix.Program
end Fresh.Interval.Where
