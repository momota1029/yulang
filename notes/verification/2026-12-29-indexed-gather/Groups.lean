import Yulang.RegisterCalls

/-! A partial read includes the index conversion, any checked translation,
    and the array bounds check. Failed blocks cannot supply any output. -/
namespace GroupedReads
variable {α β : Type}

def grouped (read : α → Option β) : List α → Option (List β)
  | a :: b :: c :: d :: rest => do
    let x ← read a
    let y ← read b
    let z ← read c
    let w ← read d
    let tail ← grouped read rest
    return x :: y :: z :: w :: tail
  | tail => tail.mapM read

theorem ordered (read : α → Option β) (xs : List α) :
    grouped read xs = xs.mapM read := by
  fun_induction grouped read xs with
  | case1 a b c d rest ih =>
    rw [ih]
    simp [List.mapM_cons, Option.bind_assoc]
  | case2 => rfl

#print axioms ordered
end GroupedReads
