import Fresh.EffectArmRows

/-! Check an arbitrary Source arm, including outgoing effects.
    Its payload and continuation may mention the local parameters.
    Every name in the generated constraints is interpreted universally. -/
namespace Fresh.Effect.ArmScope
open Interval Payload

def universal (v : Center.Declarations) : Option Center.System → Bool
  | none => false
  | some cs => (Universal.solve v cs (Universal.support cs)).isSome

theorem universal_exact (v cs) :
    universal v cs = true ↔ ∀ ρ, Payload.Holds v ρ cs := by
  cases cs with
  | none =>
    constructor
    · intro bad; contradiction
    · intro all
      obtain ⟨_,bad,_⟩ := all (fun _ => .any)
      contradiction
  | some cs =>
    rw [universal,Option.isSome_iff_exists,Universal.solve_exact]
    simp only [Payload.Holds,Option.some.injEq,exists_eq_left']
    constructor
    · intro ok ρ
      obtain ⟨σ,agree,yes⟩ := ok ρ
      exact Universal.transport yes agree
    · exact fun ok ρ => ⟨ρ,fun _ _ => rfl,ok ρ⟩

namespace Signature
variable {Γ : List Shape} {a : Shape} (sig : Signature Γ a)

structure Setting where
  world : ∀ n, World n
  facts : ∀ n, Facts n sig.bindings := fun _ b _ => (.empty,emptyValue b)
  probe : ∀ n, Probe n a := fun _ => emptyProbe a

variable (c : sig.Setting) (p : Program sig.bindings a)

def rows := p.core.infer id (home _) (c.facts _)

def analyze (d : Rules) :=
  p.check d (c.world _) id (home _) (sig.context.context d)

def conditions (d : Rules) :=
  let out := sig.analyze c p d
  d.both out.1 ((sig.answer.view d).test out.2)

def checkProgram (v : Center.Declarations) :=
  sig.contained (sig.rows c p) (c.probe _) && universal v (sig.conditions c p symbolic)

def Valid (v : Center.Declarations) :=
  (∀ t ∈ sig.exports (sig.rows c p) (c.probe _), Stable sig.outer t) ∧
    ∀ ρ, sig.conditions c p (ground v ρ)

theorem check_exact (v) : sig.checkProgram c p v = true ↔ sig.Valid c p v := by
  erw [checkProgram,Bool.and_eq_true,contained_exact,universal_exact,Valid]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ρ
  have eq := p.exactTypes (c.world _) id (home _) (sig.context.exact v ρ)
  exact (both_exact ..).trans (and_congr eq.1 ((sig.answer.exact v ρ).2 _ _ eq.2))

def inspect (e : Source sig.bindings a) (v : Center.Declarations) :=
  e.analyze.any fun body => sig.checkProgram c body v

theorem inspect_exact (e : Source sig.bindings a) (v) :
    sig.inspect c e v = true ↔ ∃ body, e.analyze = some body ∧ sig.Valid c body v := by
  simp only [inspect,Option.any_eq_true,check_exact]

theorem client {v} (ok : sig.checkProgram c p v = true) (ρ : Substitution)
    (σ : Env p.core.sites sig.bindings)
    (typed : Tracks (c.world _) (sig.context.context (ground v ρ)) (c.facts _) σ) :
    let w := c.world p.core.sites
    let out := sig.analyze c p (ground v ρ)
    let info := sig.rows c p
    ((sig.answer.view (ground v ρ)).test out.2) ∧
      w.cell.Client info.1 w.pos w.unit w.ty v ρ (Live w v ρ a out.2 info.2)
        (Echo.relay w.target (p.core.lower.reference id (home _).zone σ)) := by
  have proof := ((sig.check_exact c p v).mp ok).2 ρ
  exact ⟨proof.2,p.safe _ _ _ typed proof.1⟩

end Signature
end Fresh.Effect.ArmScope
