import Yulang.ShapeEnvelope

/-! A delayed link accepted by the full check has two unstructured
endpoints. A constructor seed at either endpoint already rules this out.
The theorem assumes the model, with no completeness assumption on seeds. -/
namespace Yulang.UnifiedInference.ShapeEnvelope

variable {P K H C : Type} {s : System P K H}
  (m : Model s C) (structured : H → Prop) (delayed : P → P → Prop)

def Admissible : Prop :=
  ∀ a b, delayed a b →
    ¬structured (m.head (m.colour a)) ∧ ¬structured (m.head (m.colour b))

def ClearSeeds : Prop :=
  ∀ a b, delayed a b → ∀ h, s.seed a h ∨ s.seed b h → ¬structured h

theorem seed_check :
    Admissible m structured delayed ↔
    ClearSeeds (s := s) structured delayed ∧ Admissible m structured delayed := by
  constructor
  · intro valid
    refine ⟨?_, valid⟩
    intro a b d h seed
    rcases seed with sa | sb
    · rw [← m.seed sa]
      exact (valid a b d).1
    · rw [← m.seed sb]
      exact (valid a b d).2
  · exact And.right

#print axioms seed_check
end Yulang.UnifiedInference.ShapeEnvelope
