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


def negate (row : Effects n E) (x : Expr n ext Bool) :=
  (wrap row x).map (!·)

def dual : Op → Op
  | .and => .or
  | .or => .and

def remaining (row : Effects n E) := residual handled row

theorem remaining_hidden (row : Effects n E) :
    ∀ o ∈ remaining row, ¬ Capturable handled o := by
  intro o mem
  simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using (List.mem_filter.mp mem).2

theorem negate_row {r : Effects n E} {x : Expr n ext Bool} (ok : Tree.BoundedBy r x) :
    Tree.BoundedBy (remaining r) (negate r x) :=
  Tree.allRequests_bind _ _ _ (bounded ok) fun _ => trivial

/-- Equality of the full effect trees. Both sides branch on the same
    left result and demand the right operand on exactly the same paths.
    In particular external requests and protected occurrences keep their
    ordering and continuations. -/
theorem de_morgan (op : Op) (l r : Effects n E) (x : Expr n ext Bool)
    (y : Unit → Expr n ext Bool) :
    negate (remaining l ++ remaining r) (lazyInfix op l r x y) =
      lazyInfix (dual op) (remaining l) (remaining r) (negate l x)
        (fun _ => negate r (y ())) := by
  have hidden : ∀ o ∈ remaining l ++ remaining r, ¬ Capturable handled o := by
    intro o mem
    rcases List.mem_append.mp mem with left|right
    · exact remaining_hidden _ _ left
    · exact remaining_hidden _ _ right
  rw [negate,no_capture hidden,lazyInfix,lazyInfix,no_capture (remaining_hidden l),
    no_capture (remaining_hidden r)]
  simp only [negate,Tree.map,Tree.bind_assoc,Tree.bind_pure]
  apply congrArg (Tree.bind _)
  funext b
  cases op <;> cases b <;> rfl

theorem double_negation (r : Effects n E) (x : Expr n ext Bool) :
    negate (remaining r) (negate r x) = wrap r x := by
  rw [negate,no_capture (remaining_hidden r)]
  simp [negate,Tree.map,Tree.bind_assoc]

/-- A comparison sequences its operands like an ordinary function.
    Even a nontrivial predicate outside the comparison remains inside
    the continuation of each choice. -/
theorem comparison (xs : List A) (ys : List B) (compare : A → B → Bool) (f : Bool → Bool)
    (ext : Signature E) :
    run (n := n) ext (((chooseAll ext xs).bind
      (fun x => (chooseAny ext ys).map (compare x))).map f) =
    .pure (xs.all fun x => ys.any fun y => f (compare x y)) := by
  simpa only [Tree.map,Tree.bind_assoc,Tree.bind_pure] using
    run_all_any (n := n) ext xs ys (fun x y => f (compare x y))

end Fresh.Condition
