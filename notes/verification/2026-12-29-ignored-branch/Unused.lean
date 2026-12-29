import Yulang.RegisterLoops

/-! After evaluation of a unit-valued arm, project away the optional
    temporary. An abort or an effect must still take the original path. -/
namespace DiscardedUnit
variable {State Result Answer : Type}

def wrap (step : State → Except Answer State) (b : Bool) (s : State) :
    Except Answer (State × Option Unit) :=
  if b then (step s).map (fun t => (t, some ())) else .ok (s, none)

def thenDo (a : Except Answer (State × Option Unit))
    (next : State → Except Answer Result) : Except Answer Result :=
  match a with
  | .error e => .error e
  | .ok (t, _) => next t

theorem discard (step : State → Except Answer State)
    (next : State → Except Answer Result) (b : Bool) (s : State) :
    thenDo (wrap step b s) next =
      if b then match step s with
        | .error e => .error e
        | .ok t => next t
      else next s := by
  cases b <;> cases h : step s <;> simp [wrap, h, Except.map, thenDo]

#print axioms discard
end DiscardedUnit
