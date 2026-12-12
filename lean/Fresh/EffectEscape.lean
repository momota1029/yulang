import Fresh.EffectBoundary

/-! The two same-key handlers of §5.4 with arbitrary payloads.
    The callback actually uses its parameter. In the second elaboration
    it is passed to a function expecting an action consumer. -/
namespace Fresh.Effect.Expr

def escape (higher : Bool) (key : Key) (mask : Permission) (x y z : Nat) : Expr [] .atom 1 :=
  let invoke : Expr [.plain .atom .atom] .atom 0 :=
    if higher then .pass (.fn (.call (.var .here) (.lit x))) (.var .here)
    else .pipe (.lit x) (.var .here)
  .handle key (fun _ => true)
    (.bind
      (.bind (.fn (.send key (.var .here)))
        (.region mask (.handle key (fun _ => true)
          (.bind invoke (.ask key y))
          (.var .here))))
      (.ask key z))
    (.var .here)

theorem escape_exact (higher : Bool) (key : Key) (mask : Permission) (x y z : Nat) :
    (escape higher key mask x y z).run =
      .ret (if mask.allows key then z else x) := by
  rw [closed]
  cases higher <;>
    simp only [escape,ask,reference,Env.put,Trace.bind,Trace.handle,visible_exact,
      and_true,Bool.false_eq_true,ite_false,ite_true] <;>
    cases mask.allows key <;> simp [Trace.bind,Trace.handle]

end Fresh.Effect.Expr
