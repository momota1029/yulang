import Yulang.I143EmptyRows685

namespace Yulang.I143.C685.TermBoundary
open Common (Ty Row rowEmpty rowJoin)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm RowTerm)
open EmptyRows (Empty)

theorem eval_row_empty {α : Type} (ρ : α → Computation) (rows : ∀ x, (ρ x).2 = rowEmpty)
    (r : RowTerm α) : r.eval Common.model ρ = rowEmpty := by
  induction r with
  | var x => exact rows x
  | empty => rfl
  | join a b ia ib =>
    change rowJoin (a.eval Common.model ρ) (b.eval Common.model ρ) = rowEmpty
    rw [ia,ib]
    apply Common.rowLe_antisymm
    · intro o h
      exact h.elim id id
    · exact Common.rowEmpty_le _

theorem observed_empty {α : Type} (ρ : α → Computation) (rows : ∀ x, (ρ x).2 = rowEmpty)
    (values : ∀ (x : α) (d : Nat), Empty (Common.observeTy d (ρ x).1))
    (t : TyTerm α) (d : Nat) : Empty (Common.observeTy d (t.eval Common.model ρ)) := by
  induction t generalizing d with
  | var x => exact values x d
  | base | bottom | top | emptyRecord | exactEmpty => trivial
  | union a b ia ib | inter a b ia ib => exact ⟨ia d,ib d⟩
  | pair a b ia ib => cases d with | zero => trivial | succ d => exact ⟨ia d,ib d⟩
  | variant l a ia => cases d with | zero => trivial | succ d => exact ia d
  | required l a ia =>
    cases d with
    | zero => trivial
    | succ d => exact ⟨ia d,trivial⟩
  | record l a b ia ib =>
    cases d with
    | zero => exact ⟨trivial,ib 0⟩
    | succ d => exact ⟨ia d,ib (d+1)⟩
  | recordDefault l a b ia ib =>
    cases d with
    | zero => exact ⟨trivial,ia 0⟩
    | succ d => exact ⟨ia (d+1),ib d⟩
  | arrow a ri b ro ia ib =>
    cases d with
    | zero => exact ⟨eval_row_empty ρ rows ro,trivial,trivial⟩
    | succ d => exact ⟨eval_row_empty ρ rows ro,ia d,ib d⟩

theorem not_term_here {α : Type} (t : TyTerm α) (ρ : α → Computation)
    (rows : ∀ x, (ρ x).2 = rowEmpty)
    (values : ∀ (x : α) (d : Nat), Empty (Common.observeTy d (ρ x).1)) :
    ¬ Common.Equivalent (t.eval Common.model ρ) RankOne.candidate :=
  fun both => EmptyRows.nonrepresentable _ (observed_empty ρ rows values t 2)
    ⟨both.1 2 1,both.2 2 1⟩

theorem no_closed_term (t : TyTerm _root_.Empty) :
    ¬ Common.Equivalent (t.eval Common.model _root_.Empty.elim) RankOne.candidate :=
  not_term_here t _ (fun x => x.elim) (fun x => x.elim)

theorem no_uniform_pole {α : Type} (t : TyTerm α) :
    ¬ ∀ ρ : α → Computation, Common.Equivalent (t.eval Common.model ρ) RankOne.candidate := by
  intro every
  let ρ : α → Computation := fun _ => (.top,rowEmpty)
  exact not_term_here t ρ (fun _ => rfl) (fun _ _ => trivial) (every ρ)

end Yulang.I143.C685.TermBoundary
