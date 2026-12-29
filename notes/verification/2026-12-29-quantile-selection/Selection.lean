import Std

/-! Local laws for selection from a stable order. Take the reference
order to be the concatenation of the sorted lower partition, the equal
partition in input order and the sorted upper partition. Values carry
their original representation, even when the comparison equates them. -/
namespace OrderSelection

variable {α : Type} (lo ties hi : List α) {k : Nat}

theorem lower (bound : k < lo.length) :
    (lo ++ ties ++ hi)[k]? = lo[k]? := by
  rw [List.append_assoc, List.getElem?_append_left bound]

theorem equal (left : lo.length ≤ k) (right : k < lo.length + ties.length) :
    (lo ++ ties ++ hi)[k]? = ties[k - lo.length]? := by
  rw [List.getElem?_append_left (by simpa using right), List.getElem?_append_right left]

theorem upper (skip : lo.length + ties.length ≤ k) :
    (lo ++ ties ++ hi)[k]? = hi[k - (lo.length + ties.length)]? := by
  rw [List.getElem?_append_right (by simpa using skip), List.length_append]

theorem adjacent {skip d : Nat} (le : skip ≤ k) :
    (k + d) - skip = k - skip + d := by omega

theorem spent {previous remaining cost cap : Nat}
    (budget : previous + remaining = cap) (ok : cost ≤ remaining) :
    previous + cost + (remaining - cost) = cap := by omega

end OrderSelection

#print axioms OrderSelection.lower
#print axioms OrderSelection.equal
#print axioms OrderSelection.upper
#print axioms OrderSelection.adjacent
#print axioms OrderSelection.spent
