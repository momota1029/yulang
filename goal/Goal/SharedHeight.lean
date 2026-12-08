import Goal.GroundDepth
import Goal.SharedAlias

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedHeight

open GroundCheck GroundDepth SharedGroundModel

/-- Height commutes with substitution when a reference is charged the
height of its assigned type. The statement is independent of occurrences. -/
theorem height_subst {α : Type} (assign : (p : Polarity) → α → Ty Empty p)
    {p : Polarity} (term : Ty α p) :
    closedHeight (term.subst assign) = height (fun q i => closedHeight (assign q i)) term := by
  apply Ty.rec
    (motive_1 := fun _ t => closedHeight (t.subst assign) =
      height (fun q i => closedHeight (assign q i)) t)
    (motive_2 := fun _ fields => closedRows (fields.subst assign) =
      rowHeight (fun q i => closedHeight (assign q i)) fields)
    (t := term)
  all_goals intros; simp_all [closedHeight,closedRows,height,rowHeight,Ty.subst,RecordTy.subst]

theorem syntax_height_bound {α : Type} (value : (p : Polarity) → α → Nat)
    (bound : Nat) (bounded : ∀ p i, value p i ≤ bound)
    {p : Polarity} (term : Ty α p) :
    height value term ≤ nodeCount term + bound := by
  apply Ty.rec
    (motive_1 := fun _ t => height value t ≤ nodeCount t + bound)
    (motive_2 := fun _ f => rowHeight value f ≤ fieldCount f + bound)
    (t := term)
  all_goals intros
  case param p i =>
    exact Nat.le_trans (bounded p i) (by simp [nodeCount])
  all_goals simp only [height,rowHeight,nodeCount,fieldCount]; omega

/-- The expansion can be exponentially wide, but its constructor depth
is at most the total number of written nodes in the sharing table. -/
theorem expansion_height {n : Nat} (t : Table n) (p : Polarity) (i : Fin n) :
    closedHeight (expand t p i) ≤ codeSize t := by
  induction t generalizing p with
  | empty => exact i.elim0
  | @extend k older code ih =>
    by_cases earlier : i.val<k
    · let j : Fin k := ⟨i.val,earlier⟩
      have eq : j.castSucc=i := Fin.ext rfl
      rw [← eq,previous_value]
      exact Nat.le_trans (ih p j) (by simp only [codeSize]; omega)
    · have last : i=Fin.last k := Fin.ext (by change i.val=k; have h:=i.isLt; omega)
      rw [last,latest_value,height_subst]
      have cap := syntax_height_bound (fun q j => closedHeight (expand older q j))
        (codeSize older) (fun q j => ih q j) (code p)
      exact Nat.le_trans cap (by cases p <;> simp only [codeSize] <;> omega)

theorem expanded_term_bound {n : Nat} (t : Table n) {p : Polarity} (term : Ty (Fin n) p) :
    closedHeight (term.subst (expand t)) ≤ nodeCount term + codeSize t := by
  rw [height_subst]
  exact syntax_height_bound _ _ (expansion_height t) term

end Yulang.Goal.SharedHeight
