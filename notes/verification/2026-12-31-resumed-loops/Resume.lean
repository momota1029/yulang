import Yulang.RegisterLoops

/-! Each answer has its own state after the pending iteration. The handler
    decides how often and in which order to ask for the suffix. -/
namespace Yulang.RegisterLoops
variable {S I E A R : Type}

theorem shots (step : S → I → Except E S) (probe : S → I → Option S)
    (sound : ∀ s x t, probe s x = some t → step s x = .ok t)
    (handle : (A → Except E S) → R) (finish : A → Except E S)
    (budget : A → Nat) (rest : List I) :
    handle (fun a => (finish a).bind fun s =>
        let next := advance probe (budget a) s rest
        run step next.1 next.2) =
    handle (fun a => (finish a).bind fun s => run step s rest) := by
  congr 1
  funext a
  cases finish a with
  | error => rfl
  | ok s => exact resume step probe sound (budget a) s rest

theorem cursor (first : Int) (pos done : Nat) :
    (first + ↑pos + 1) + ↑done = first + ↑(pos + 1 + done) := by omega

#print axioms shots
#print axioms cursor
end Yulang.RegisterLoops
