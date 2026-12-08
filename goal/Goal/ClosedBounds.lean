import Goal.LexicalWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedBounds

open Lexical

/-- Precisely the clause shape needed for the exact part of the checker at
a *known* assignment. Demand acceptance is already exact on closed types. -/
def SupportedAt (scheme : Scheme) (a : Assignment scheme.parameters) : Prop :=
  ∀ b ∈ scheme.bounds,
    match b with
    | .subtype _ target => RecordDecision.supported (target.subst a) = true
    | .accepts _ _ => True

def Satisfies (scheme : Scheme) (a : Assignment scheme.parameters) : Prop :=
  ∀ b ∈ scheme.bounds, Apply.Holds a b

theorem verifies_iff (scheme : Scheme) (a : Assignment scheme.parameters)
    (finiteShape : SupportedAt scheme a) :
    LexicalWitness.verifies scheme a = true ↔ Satisfies scheme a := by
  refine ⟨?_,?_⟩
  · intro passed b mem
    exact LexicalWitness.checks_sound a b (List.all_eq_true.mp passed b mem)
  · intro holds
    apply List.all_eq_true.mpr
    intro b mem
    have shape := finiteShape b mem
    cases b with
    | subtype p q =>
      exact (SubtypeWitness.check_exact_on_fragment (p.subst a) (q.subst a) shape).mpr (holds _ mem)
    | accepts p d =>
      exact (GroundCheck.accepts_iff (p.subst a) (d.subst a)).mpr (holds _ mem)

/-- An exact finite search on a provided list of compatible assignments.
This does not posit a complete list or a depth bound for arbitrary schemes. -/
def spend (scheme : Scheme) (candidates : List (Assignment scheme.parameters)) : Bool :=
  candidates.any (LexicalWitness.verifies scheme)

theorem spend_iff (scheme : Scheme) (candidates : List (Assignment scheme.parameters))
    (shape : ∀ a ∈ candidates, SupportedAt scheme a) :
    spend scheme candidates = true ↔
      ∃ a ∈ candidates, Satisfies scheme a := by
  constructor
  · intro hit
    obtain ⟨a,h,ok⟩ := List.any_eq_true.mp hit
    exact ⟨a,h,(verifies_iff scheme a (shape a h)).mp ok⟩
  · rintro ⟨a,has,good⟩
    exact List.any_eq_true.mpr ⟨a,has,(verifies_iff scheme a (shape a has)).mpr good⟩

/-- If all leaf comparisons are within the exact closed fragment, the
bounded checker is complete on its explicitly generated product palette,
not on all possible finite types. The bound is on combinations only. -/
theorem mixing_iff (scheme : Scheme)
    (shape : ∀ a, PaletteWalk.permitted (LexicalWitness.palette scheme) a →
      SupportedAt scheme (LexicalWitness.installViews a)) :
    LexicalWitness.checksMixed scheme = true ↔
      PaletteWalk.factorCount scheme.parameters (LexicalWitness.palette scheme) ≤ 64 ∧
      ∃ a, PaletteWalk.permitted (LexicalWitness.palette scheme) a ∧
        Satisfies scheme (LexicalWitness.installViews a) := by
  unfold LexicalWitness.checksMixed
  rw [PaletteWalk.bounded_exact]
  constructor
  · rintro ⟨cp,a,policy,positive⟩
    exact ⟨cp,a,policy,(verifies_iff _ _ (shape a policy)).mp positive⟩
  · rintro ⟨cp,a,policy,model⟩
    exact ⟨cp,a,policy,(verifies_iff _ _ (shape a policy)).mpr model⟩

theorem closed_scheme_exact (scheme : Scheme) (noParameters : scheme.parameters = 0)
    (fragment : SupportedAt scheme (LexicalWitness.proposal scheme)) :
    LexicalWitness.hasWitness scheme = true ↔ ∃ t, scheme.Instance t := by
  constructor
  · exact LexicalWitness.witnessed scheme
  · rintro ⟨t,⟨a,_,holds,_⟩⟩
    have equal : a = LexicalWitness.proposal scheme := by
      funext p i
      exact (Fin.cast noParameters i).elim0
    have proof : Satisfies scheme a := by
      intro b mem
      cases b <;> exact holds _ mem
    rw [equal] at proof
    have ready := (verifies_iff scheme _ fragment).mpr proof
    exact LexicalWitness.first_proposal_accepts scheme ready

end Yulang.Goal.ClosedBounds

