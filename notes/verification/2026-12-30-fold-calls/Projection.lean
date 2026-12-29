import Std

namespace FixedArguments

-- none selects the current input. Some holds a fixed argument.
abbrev Input := Option Int
def read (x : Int) (a : Input) : Int := a.getD x
def update (x : Int) (p : Input × Int) : Int :=
  if p.1.isSome then p.2 else x

theorem refresh (args : List Input) (x prev : Int) :
    (args.zip (args.map (read prev))).map (update x) = args.map (read x) := by
  induction args with
  | nil => rfl
  | cons a t h =>
    cases a <;> exact congrArg (List.cons _) h

#print axioms refresh
end FixedArguments
