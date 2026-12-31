import Std

namespace Yulang.Entry
variable {Code Shape Env Plan Result : Type}

/-- Only structural lowering is reusable. Execution reads the current environment. -/
theorem rebind (lower : Code → Shape → Plan) (shape : Env → Shape)
    (run : Plan → Env → Result) (site : Code) (prior current : Env)
    (guard : shape prior = shape current) :
    run (lower site (shape prior)) current = run (lower site (shape current)) current := by
  rw [guard]

/-- A decline has no visible result. A result includes any committed error. -/
def choose (f g : Env → Option Result) (ordinary : Env → Result) (e : Env) : Result :=
  (f e).getD ((g e).getD (ordinary e))

theorem prefer (f g : Env → Option Result) (ordinary : Env → Result)
    (hf : ∀ e r, f e = some r → r = ordinary e)
    (hg : ∀ e r, g e = some r → r = ordinary e) (e : Env) :
    choose f g ordinary e = choose g f ordinary e := by
  unfold choose
  cases a : f e with
  | none => rfl
  | some x =>
    cases b : g e with
    | none => rfl
    | some y => exact (hf e x a).trans (hg e y b).symm

#print axioms rebind
#print axioms prefer
end Yulang.Entry
