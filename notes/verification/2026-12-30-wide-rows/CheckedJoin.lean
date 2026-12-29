import IntegerSubproblems

namespace IntegerSubproblems

-- A partial join may reject an intermediate result. Any tree it
-- accepts also evaluates with the original mathematical operation.
def checked (op : Int → Int → Int) (fits : Int → Bool) (x y : Int) : Option Int :=
  if fits (op x y) then some (op x y) else none

theorem accept (op : Int → Int → Int) (fits : Int → Bool)
    (leaf : Int → Option Int) (a b x z : Int)
    (h : Value leaf (checked op fits) a b x z) :
    Value leaf (fun l r => some (op l r)) a b x z := by
  induction h with
  | done h => exact .done h
  | step no _ _ join left right =>
    apply Value.step no left right
    unfold checked at join
    split at join
    · exact join
    · contradiction

-- Both attempts keep the same base cases. A discarded failed table
-- leaves no premises to discharge for a later successful attempt.
theorem retry (op : Int → Int → Int) (small large : Int → Bool)
    (leaf : Int → Option Int) (a b x z : Int)
    (h : Value leaf (checked op small) a b x z ∨ Value leaf (checked op large) a b x z) :
    Value leaf (fun l r => some (op l r)) a b x z :=
  h.elim (accept op small leaf a b x z) (accept op large leaf a b x z)

#print axioms retry

end IntegerSubproblems
