import Goal.Apply

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CloseWrittenType

mutual
  def close {α : Type} {p : Polarity} : Ty α p → Option (Ty Empty p)
    | .param _ => none
    | .int => some .int
    | .bool => some .bool
    | .unit => some .unit
    | .any => some .any
    | .never => some .never
    | .nominal k => some (.nominal k)
    | .arrow d r => do
      let d' ← close d
      let r' ← close r
      some (.arrow d' r')
    | .union a b => do
      let a' ← close a
      let b' ← close b
      some (.union a' b')
    | .inter a b => do
      let a' ← close a
      let b' ← close b
      some (.inter a' b')
    | .record rows => (closeRows rows).map Ty.record
  termination_by structural t => t

  def closeRows {α : Type} {p : Polarity} : RecordTy α p → Option (RecordTy Empty p)
    | .nil => some .nil
    | .cons label v rest => do
      let v' ← close v
      let rest' ← closeRows rest
      some (.cons label v' rest')
  termination_by structural rows => rows
end

private theorem close_works {α : Type} {p : Polarity} (term : Ty α p) :
    ∀ (a : (q : Polarity) → α → Ty Empty q) (t : Ty Empty p),
      close term = some t → term.subst a = t := by
  apply Ty.rec (motive_1 := fun _ term =>
      ∀ (a : (q : Polarity) → α → Ty Empty q) t, close term = some t → term.subst a = t)
    (motive_2 := fun _ rows =>
      ∀ (a : (q : Polarity) → α → Ty Empty q) fs, closeRows rows = some fs → rows.subst a = fs)
    (t := term)
  case arrow =>
    intro p d r hd hr a t got
    cases ed : close d <;> cases er : close r <;> simp_all [close,Ty.subst]
  case union =>
    intro l r hl hr a t got
    cases el : close l <;> cases er : close r <;> simp_all [close,Ty.subst]
  case inter =>
    intro l r hl hr a t got
    cases el : close l <;> cases er : close r <;> simp_all [close,Ty.subst]
  case record =>
    intro p fs h a t got
    cases e : closeRows fs <;> simp_all [close,Ty.subst]
  case cons =>
    intro p label t rest ht hr a out got
    cases et : close t <;> cases er : closeRows rest <;> simp_all [closeRows,RecordTy.subst]
  all_goals intros; simp_all [close,closeRows,Ty.subst,RecordTy.subst]

/-- The closed-type reader never supplies an answer from the assignment;
every successful result has exactly the same meaning for *all* assignments. -/
theorem closed_subst {α : Type} {p : Polarity} (term : Ty α p) (t : Ty Empty p)
    (ok : close term = some t) (a : (q : Polarity) → α → Ty Empty q) : term.subst a = t :=
  close_works term a t ok

def paramName {α : Type} {p : Polarity} : Ty α p → Option α
  | .param i => some i
  | _ => none

theorem referenced_parameter {α : Type} {p : Polarity} (term : Ty α p) (i : α)
    (read : paramName term = some i) : term = .param i := by
  cases term <;> simp_all [paramName]

end Yulang.Goal.CloseWrittenType
