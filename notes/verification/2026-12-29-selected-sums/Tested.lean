import Yulang.RegisterCalls

/-! Compare the current element and immediately use it in a conditional
    fold. Neither the order nor the orientation of the operation changes. -/
namespace Tested
variable {α β : Type}

def step (f : α → β → α) (a : α) (p : Bool × β) :=
  if p.1 then f a p.2 else a

theorem ordered (f : α → β → α) (test : β → Bool) (xs : List β) (seed : α) :
    (xs.map fun x => (test x, x)).foldl (step f) seed =
      xs.foldl (fun a x => if test x then f a x else a) seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, ih, step]

theorem changed (test : β → Bool) (xs : List β) :
    (xs.map fun x => (test x, x)).any Prod.fst = xs.any test := by
  simp [Function.comp_def]

#print axioms ordered
#print axioms changed
end Tested
