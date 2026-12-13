import Yulang.JunctionEffects

/-! §5.9. Insert the library handler at each condition boundary.
    The second operand is outside the first operand's continuations.
    Both rows contribute statically, including a skipped right operand. -/
namespace Fresh.Condition
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects
variable {E A : Type} {n : Nat} [DecidableEq E] {ext : Signature E}

abbrev Effects (n : Nat) (E : Type) := Row n (Operation E)
abbrev Expr (n : Nat) (ext : Signature E) (A : Type) := Tree n (signature ext) A

def needs (row : Effects n E) := row.any fun o => decide (Capturable handled o)

theorem needed (row : Effects n E) : needs row = true ↔ ∃ o ∈ row, Capturable handled o := by
  simp only [needs,List.any_eq_true,decide_eq_true_eq]

/-- A static decision. In particular a protected occurrence alone cannot
    select the implicit handler. -/
def wrap (row : Effects n E) (x : Expr n ext Bool) :=
  if needs row then run ext x else x

theorem correct {row : Effects n E} {x : Expr n ext Bool} (valid : Tree.BoundedBy row x) :
    wrap row x = run ext x := by
  unfold wrap
  split
  · rfl
  next no =>
    apply Eq.symm
    apply run_uncaptured
    exact Tree.allRequests_mono _ _ (fun o mem yes => no ((needed row).mpr ⟨o,mem,yes⟩)) x valid

theorem bounded {row : Effects n E} {x : Expr n ext Bool} (valid : Tree.BoundedBy row x) :
    Tree.BoundedBy (residual handled row) (wrap row x) := by
  rw [correct valid]
  exact run_bounded _ _ _ valid

def branch (row : Effects n E) (x : Expr n ext Bool) (yes no : Unit → Expr n ext A) :=
  (wrap row x).bind fun b => if b then yes () else no ()

theorem branch_result {row : Effects n E} {x : Expr n ext Bool} (valid : Tree.BoundedBy row x)
    {b} (hit : run ext x = .pure b) (yes no : Unit → Expr n ext A) :
    branch row x yes no = (if b then yes () else no ()) := by
  rw [branch,correct valid,hit,Tree.bind_pure]

theorem branch_row {r a b : Effects n E} {x : Expr n ext Bool} {yes no : Unit → Expr n ext A}
    (ok : Tree.BoundedBy r x) (left : Tree.BoundedBy a (yes ())) (right : Tree.BoundedBy b (no ())) :
    Tree.BoundedBy (residual handled r ++ a ++ b) (branch r x yes no) := by
  apply Tree.allRequests_bind
  · apply Tree.allRequests_mono _ _ _ _ (bounded ok)
    exact fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  · intro val
    cases val
    · exact Tree.allRequests_mono _ _ (fun _ h => List.mem_append_right _ h) _ right
    exact Tree.allRequests_mono _ _ (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) _ left

inductive Op where | and | or

def stop : Op → Bool
  | .and => false
  | .or => true

def lazyInfix (op : Op) (l r : Effects n E) (x : Expr n ext Bool) (y : Unit → Expr n ext Bool) :=
  (wrap l x).bind fun first => if first = stop op then .pure first else wrap r (y ())

theorem lazy_row (op : Op) {l r : Effects n E} {x : Expr n ext Bool} {y : Unit → Expr n ext Bool}
    (left : Tree.BoundedBy l x) (right : Tree.BoundedBy r (y ())) :
    Tree.BoundedBy (residual handled l ++ residual handled r) (lazyInfix op l r x y) := by
  apply Tree.allRequests_bind
  · exact Tree.allRequests_mono _ _ (fun _ h => List.mem_append_left _ h) _ (bounded left)
  · intro val
    split
    · trivial
    exact Tree.allRequests_mono _ _ (fun _ h => List.mem_append_right _ h) _ (bounded right)

theorem short (op : Op) {l : Effects n E} {x : Expr n ext Bool} (left : Tree.BoundedBy l x)
    (hit : run ext x = .pure (stop op)) (r y) :
    lazyInfix op l r x y = .pure (stop op) := by
  rw [lazyInfix,correct left,hit,Tree.bind_pure,ite_eq_left rfl]

theorem next (op : Op) {l r : Effects n E} {x : Expr n ext Bool} {y : Unit → Expr n ext Bool}
    (left : Tree.BoundedBy l x) (right : Tree.BoundedBy r (y ()))
    (hit : run ext x = .pure (!stop op)) :
    lazyInfix op l r x y = run ext (y ()) := by
  rw [lazyInfix,correct left,hit,Tree.bind_pure,correct right]
  cases op <;> rfl


/-- If both operands were inside the same handler, the left ret
    would discard the continuation containing the right operand. -/
theorem empty_any_or (y : Unit → Expr n ext Bool) (r) :
    lazyInfix .or [raw .finish] r ((chooseAny ext ([] : List Bool)).map id) y = wrap r (y ()) := by
  simp [lazyInfix,wrap,needs,chooseAny,finish,Tree.map,run,operationBody,
    handled,Capturable,raw,stop]

theorem empty_all_and (y : Unit → Expr n ext Bool) (r) :
    lazyInfix .and [raw .finish] r ((chooseAll ext ([] : List Bool)).map id) y = wrap r (y ()) := by
  simp [lazyInfix,wrap,needs,chooseAll,finish,Tree.map,run,operationBody,
    handled,Capturable,raw,stop]

theorem no_capture {row : Effects n E} (hidden : ∀ o ∈ row, ¬ Capturable handled o)
    (x : Expr n ext Bool) : wrap row x = x := by
  exact ite_eq_right (fun yes => by
    obtain ⟨o,mem,h⟩ := (needed row).mp yes
    exact hidden o mem h)

end Fresh.Condition
