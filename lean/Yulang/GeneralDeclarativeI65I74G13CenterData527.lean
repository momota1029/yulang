import Init

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

structure CenterReceipt527 where
  binder : Nat
  first : Nat
  later : Nat
  firstCenter : Nat
  laterCenter : Nat
  deriving DecidableEq, Repr

def FromExactOriginalPosition527 {Arg : Type} (center : Arg → Nat) (binders : List Nat) (args : List Arg)
    (r : CenterReceipt527) : Prop :=
  r.first < r.later ∧
  binders[r.first]? = some r.binder ∧ binders[r.later]? = some r.binder ∧
  (∀ k < r.first, binders[k]? ≠ some r.binder) ∧
  ∃ a b : Arg, args[r.first]? = some a ∧ args[r.later]? = some b ∧
    center a = r.firstCenter ∧ center b = r.laterCenter ∧ center a ≠ center b

def ExactCenterTape527 {Arg : Type} (center : Arg → Nat) (binders : List Nat) (args : List Arg) (rs : List CenterReceipt527) : Prop :=
  rs.Pairwise (fun a b => a.later < b.later) ∧
    ∀ r, r ∈ rs ↔ FromExactOriginalPosition527 center binders args r

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
