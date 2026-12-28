import Yulang.RegisterCalls

/-! Every row produces one bit by a comparison. The two entries of its
    table include any surrounding boolean operations on that bit. -/
namespace Threshold
variable {α β : Type}

def table (f : Bool → Bool) (b : Bool) := if b then f true else f false

theorem bit (f : Bool → Bool) (b : Bool) : table f b = f b := by cases b <;> rfl

theorem select (xs : List α) (test : α → Bool) (f : Bool → Bool) (value : α → β)
    (start : List β) :
    xs.foldl (fun acc x => if table f (test x) then acc ++ [value x] else acc) start =
      start ++ (xs.filter fun x => f (test x)).map value := by
  simp only [bit]
  exact Yulang.RegisterCalls.append_selected xs (fun x => f (test x)) value start

#print axioms bit
#print axioms select
end Threshold
