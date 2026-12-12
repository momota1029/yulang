import Fresh.EffectPayloadLambda

/-! Check the argument at one caller-chosen instance. The entire
    domain is offered to the callback. An application of the exposed
    function must supply a subtype of that domain. Effects and the
    compiled closure are unchanged. -/
namespace Fresh.Effect
open Interval
open Named (Term Value eval)

abbrev EndoShape := Shape.plain .atom .atom

namespace Payload

def restrict (d : Rules) (t : Term) (f : Result d EndoShape) : Result d EndoShape :=
  let body := f.2 (d.one t)
  (d.both f.1 (d.both body.1 (d.require body.2 t)),
   fun arg => (d.require arg t,d.one t))

theorem restrict_exact {v ρ} {x : Result symbolic EndoShape} {y : Result (ground v ρ) EndoShape}
    (same : Agrees x y) (t) :
    Agrees (restrict symbolic t x) (restrict (ground v ρ) t y) := by
  have body := same.2 _ _ (same_one v ρ t)
  refine ⟨(both_exact ..).trans (and_congr same.1 ((both_exact ..).trans
    (and_congr body.1 (require_exact body.2 t)))),?_⟩
  intro l r m
  exact ⟨require_exact m t,same_one v ρ t⟩

/-- The test quantifies over inputs, even if the returned closure is
    never called. A single observed run cannot establish this premise. -/
theorem restrict_ground (v ρ t) (f : Result (ground v ρ) EndoShape) :
    (restrict (ground v ρ) t f).1 ↔ f.1 ∧
      (f.2 (fun x => Center.Le v x (eval ρ t))).1 ∧
      ∀ y, (f.2 (fun x => Center.Le v x (eval ρ t))).2 y → Center.Le v y (eval ρ t) := Iff.rfl

theorem restrict_sound {n v ρ} {w : World n} {f : Result (ground v ρ) EndoShape}
    {e : Estimate n EndoShape} {r : Run n EndoShape}
    (ok : Certified w f e r) (t) : Certified w (restrict (ground v ρ) t f) e r := by
  intro cond
  apply (ok cond.1).mono (fun _ => id) (fun _ _ => id)
  intro fn valid arg info x hasArg fits
  have accepted : Center.Le v (w.ty x) (eval ρ t) := fits _ hasArg
  have step := valid ((ground v ρ).one t) info x accepted cond.2.1
  exact step.mono (fun _ => id) (fun _ _ => id) (fun _ y => cond.2.2 _ y)

def Program.endo (t : Term) (f : Program Γ EndoShape) : Program Γ EndoShape where
  core := f.core
  check d w s z δ := restrict d t (f.check d w s z δ)
  exactTypes {_ _ _} w s z {_ _} h := restrict_exact (f.exactTypes w s z h) t
  safe {_ _ _} w s z {_ _ _} h := restrict_sound (f.safe w s z h) t

end Payload
end Fresh.Effect
