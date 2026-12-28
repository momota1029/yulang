import Yulang.RegisterCalls

/-! A spread already denotes a sequence when the product is built.
    The remaining pieces on its right are single values, read last to
    first into a local buffer. Left pieces can be entire sequences. -/
namespace LastSpread
variable {α : Type}

def before (chunks : List (List α)) (acc : List α) :=
  chunks.foldr (· ++ ·) acc

theorem assemble (chunks : List (List α)) (spread suffix : List α) :
    before chunks (suffix.reverse.reverse.foldl (fun xs x => xs ++ [x]) spread) =
    before chunks (spread ++ suffix) := by
  rw [List.reverse_reverse]
  induction suffix generalizing spread with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [List.append_assoc]

theorem keepTail (chunks : List (List α)) (xs suffix : List α) (skip : Nat) :
    before chunks (xs.drop skip ++ suffix) =
    chunks.flatten ++ (xs.drop skip ++ suffix) := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    simp only [before, List.foldr_cons, List.flatten_cons, List.append_assoc] at *
    rw [ih]

#print axioms assemble
#print axioms keepTail
end LastSpread
