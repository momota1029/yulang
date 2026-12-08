import Goal.SharedCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedAlias

open SharedGroundModel SharedCertificate

private theorem lift_param {n : Nat} {p : Polarity} (term : Ty (Fin n) p)
    (j : Fin (n+1)) (seen : lift term = .param j) :
    ∃ i, term = .param i ∧ i.castSucc = j := by
  cases term <;> try contradiction
  case param i =>
    have same : (Ty.param i.castSucc : Ty (Fin (n+1)) p) = .param j := seen
    injection same with _ eq
    exact ⟨i,rfl,eq⟩

/-- If a stored definition is just an alias, its referenced slot is
strictly earlier. This also holds after lifting into the whole table. -/
theorem alias_decreases {n : Nat} (t : Table n) (p : Polarity) (i j : Fin n)
    (seen : definition t p i = .param j) : j.val < i.val := by
  induction t with
  | empty => exact i.elim0
  | @extend k older value ih =>
    by_cases earlier : i.val < k
    · let atOld : Fin k := ⟨i.val,earlier⟩
      have link : atOld.castSucc = i := Fin.ext rfl
      rw [← link,previous_definition] at seen
      obtain ⟨q,eq,same⟩ := lift_param _ _ seen
      have less := ih atOld q eq
      rw [← same,← link]
      exact less
    · have last : i = Fin.last k := Fin.ext (by change i.val = k; have b := i.isLt; omega)
      rw [last,latest_definition] at seen
      obtain ⟨q,_,same⟩ := lift_param _ _ seen
      rw [← same,last]
      exact q.isLt

/-- Follow only aliases at the outermost position. Compound subexpressions
retain their references, even in the highest node of a sharing tower. -/
def chase {n : Nat} (t : Table n) : Nat → {p : Polarity} →
    Ty (Fin n) p → Ty (Fin n) p
  | 0,_,term => term
  | budget+1,p,.param i => chase t budget (definition t p i)
  | _+1,_,term => term

theorem chase_expands {n : Nat} (t : Table n) (fuel : Nat) {p : Polarity}
    (term : Ty (Fin n) p) : (chase t fuel term).subst (expand t) = term.subst (expand t) := by
  induction fuel generalizing term with
  | zero => rfl
  | succ k ih =>
    cases term <;> try rfl
    case param i =>
      change (chase t k (definition t p i)).subst (expand t) = expand t p i
      rw [ih,definition_expands]

def AtHead {α : Type} {p : Polarity} : Ty α p → Prop
  | .param _ => False
  | _ => True

private def AliasBudget {n : Nat} (budget : Nat) {p : Polarity} : Ty (Fin n) p → Prop
  | .param i => i.val < budget
  | _ => True

theorem head_after_budget {n : Nat} (t : Table n) (budget : Nat) {p : Polarity}
    (term : Ty (Fin n) p) (ready : AliasBudget budget term) : AtHead (chase t budget term) := by
  induction budget generalizing term with
  | zero =>
    cases term <;> try exact True.intro
    case param i => exact False.elim (Nat.not_lt_zero _ ready)
  | succ k ih =>
    cases term <;> try exact True.intro
    case param i =>
      change i.val < k+1 at ready
      apply ih
      generalize eq : definition t p i = code
      cases code <;> try exact True.intro
      case param j =>
        have less := alias_decreases t p i j eq
        exact Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ ready)

def root {n : Nat} (t : Table n) {p : Polarity} (term : Ty (Fin n) p) : Ty (Fin n) p :=
  chase t n term

theorem root_expands {n : Nat} (t : Table n) {p : Polarity} (term : Ty (Fin n) p) :
    (root t term).subst (expand t) = term.subst (expand t) :=
  chase_expands t n term

theorem root_is_head {n : Nat} (t : Table n) {p : Polarity} (term : Ty (Fin n) p) :
    AtHead (root t term) := by
  apply head_after_budget
  cases term <;> try exact True.intro
  case param i => exact i.isLt

end Yulang.Goal.SharedAlias
