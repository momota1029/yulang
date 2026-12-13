import Fresh.UnionProgram
import Fresh.Fatal

/-! Connect stack results to the existing shallow-handler semantics.
    A depth cutoff has no trace. For compiled programs this is the only
    reason for not observing one. A fatal stop is an observed outcome. -/
namespace Fresh.Interval.UnionFlow
open Fresh.Effect
variable {n : Nat} {β γ : Type}

def observe : Outcome → Option (Fatal.Run n Value)
  | .ok v => some (Fatal.value v)
  | .abort msg => some (Fatal.stop msg)
  | .stuck | .timeout => none

namespace Module
variable {m : Module} {i a p} (hit : (m.build i a).program = some p)
  (depth : Nat) (v : Value) (arg : v.kind = a)
include hit arg

theorem trace (row : Row n) :
    let x := drive p.code depth i v
    observe (n := n) x = observe (run m.defs depth i v) ∧
    (observe (n := n) x = none ↔ x = .timeout) ∧
    ∀ t, observe x = some t →
      t.Fits row (Except.casesOn · (fun _ => True) (fun w => p.returns w.kind = true)) := by
  obtain ⟨eq,safe⟩ := (m.verified i a).execute p hit depth v arg
  refine ⟨congrArg observe eq,?_⟩
  cases e : drive p.code depth i v <;> rw [e] at safe
  · exact ⟨by simp [observe],fun _ h => by cases h; exact safe⟩
  · exact ⟨by simp [observe],fun _ h => by cases h; exact Fatal.no_effect ..⟩
  · simp [observe]
  · contradiction

/-- No finite return to a caller or a handler is possible when the
    inferred result union is empty. The original message survives. -/
theorem never_handled (emptyResult : ∀ k, p.returns k = false)
    (k : Value → Fatal.Run n β) (o : Mark n) (test : Nat → Bool)
    (normal : β → Fatal.Run n γ) (arm : Nat → (Nat → Fatal.Run n β) → Fatal.Run n γ) :
    let x := drive p.code depth i v
    x = .timeout ∨ ∃ msg, run m.defs depth i v = .abort msg ∧
      (observe x).map (fun t => Fatal.handle o test normal arm (Fatal.bind t k)) =
        some (Fatal.stop msg) := by
  obtain ⟨eq,safe⟩ := (m.verified i a).execute p hit depth v arg
  rw [← eq]
  cases e : drive p.code depth i v <;> rw [e] at safe
  · simp [Outcome.Safe,emptyResult] at safe
  · exact .inr ⟨_,rfl,by rw [observe,Option.map_some,Fatal.no_continuation,Fatal.no_handler]⟩
  · exact .inl rfl
  · contradiction

end Module
end Fresh.Interval.UnionFlow
