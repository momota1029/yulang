import Fresh.EffectEliminate

/-! A signature may have unknown outer types. Keep the operation
    variable universal, and expose the remaining constraints to clients. -/
namespace Fresh.Effect.ArmScope.Signature
open Interval Payload
variable {Γ : List Shape} {a : Shape} (sig : Signature Γ a)
  (c : sig.Setting) (p : Program sig.bindings a)

def Uniform (i : Nat) (v : Center.Declarations) (ρ : Substitution) :=
  (∀ t ∈ sig.exports (sig.rows c p) (c.probe _), Stable sig.outer t) ∧
    ∀ x, sig.conditions c p (ground v (Parametric.vary ρ i x))

def generate (i : Nat) : Option Center.System :=
  if sig.contained (sig.rows c p) (c.probe _) then
    (sig.conditions c p symbolic).map (Parametric.eliminate i)
  else none

theorem conditions_exact (v ρ) :
    Payload.Holds v ρ (sig.conditions c p symbolic) ↔ sig.conditions c p (ground v ρ) := by
  have eq := p.exactTypes (c.world _) id (home _) (sig.context.exact v ρ)
  exact (both_exact ..).trans (and_congr eq.1 ((sig.answer.exact v ρ).2 _ _ eq.2))

theorem generate_exact (i v ρ) :
    Payload.Holds v ρ (sig.generate c p i) ↔ sig.Uniform c p i v ρ := by
  simp only [generate,Uniform,← conditions_exact,← contained_exact,Payload.Holds]
  split
  · rename_i contained
    cases sig.conditions c p symbolic with
    | none =>
      simp only [Option.map_none,reduceCtorEq,false_and,exists_false]
      exact iff_of_false id fun m => m.2 .any
    | some cs =>
      simp only [contained,true_and,Option.map_some,Option.some.injEq,exists_eq_left',
        Parametric.eliminate_exact]
  · rename_i bad
    simp [bad]

theorem generated_principal (i v ρ) :
    (∃ cs out, sig.generate c p i = some cs ∧ Center.infer v cs = some out ∧
      Center.Admits v out ρ) ↔ sig.Uniform c p i v ρ := by
  rw [← generate_exact]
  simp only [Payload.Holds,← Center.principal,exists_and_left]

theorem traditional (i v) :
    sig.Valid c p v ↔ ∀ ρ, sig.Uniform c p i v ρ := by
  constructor
  · exact fun ok _ => ⟨ok.1,fun _ => ok.2 _⟩
  · intro all
    refine ⟨(all (fun _ => .any)).1,fun ρ => ?_⟩
    have eq : Parametric.vary ρ i (ρ i) = ρ := by
      funext j
      by_cases e : j = i <;> simp [Parametric.vary,e]
    have yes := (all ρ).2 (ρ i)
    rw [eq] at yes
    exact yes

theorem uniform_client {i v ρ} (ok : sig.Uniform c p i v ρ) (x : Named.Value)
    (σ : Env p.core.sites sig.bindings)
    (typed : Tracks (c.world _) (sig.context.context (ground v (Parametric.vary ρ i x)))
      (c.facts _) σ) :
    let τ := Parametric.vary ρ i x
    let w := c.world p.core.sites
    let out := sig.analyze c p (ground v τ)
    let info := sig.rows c p
    ((sig.answer.view (ground v τ)).test out.2) ∧
      w.cell.Client info.1 w.pos w.unit w.ty v τ (Live w v τ a out.2 info.2)
        (Echo.relay w.target (p.core.lower.reference id (home _).zone σ)) :=
  ⟨(ok.2 x).2,p.safe _ _ _ typed (ok.2 x).1⟩

end Fresh.Effect.ArmScope.Signature
