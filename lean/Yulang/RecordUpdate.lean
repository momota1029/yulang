import Yulang.FieldInference

/-! Product operations on the fixed layout of a record. The evaluator
binds the source and replacement once before projecting any field. -/
namespace Yulang.UnifiedInference.FieldInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open InfiniteRowHygiene (emptyRow)
open RecursiveEffects (SchemeEnv)

variable {n : Nat} {Key Atom α : Type} {Γ : List Shape}
  {names : List Nat} {l out other : Layout} {name y : Nat}

def Slot.replace {names l name out} : Slot names l name out →
    Value n Key Atom l.shape → Value n Key Atom out.shape → Value n Key Atom l.shape
  | .last, _, x => x
  | .first, v, x => (x, v.2)
  | .next _ p, v, x => (v.1, p.replace v.2 x)

theorem Slot.read_replace (p : Slot names l name out)
    (v : Value n Key Atom l.shape) (x : Value n Key Atom out.shape) :
    p.read (p.replace v x) = x := by
  induction p with
  | last | first => rfl
  | next _ p ih => exact ih v.2 x

theorem Slot.read_other (p : Slot names l name out) (q : Slot names l y other)
    (diff : name ≠ y) (v : Value n Key Atom l.shape) (x : Value n Key Atom out.shape) :
    q.read (p.replace v x) = q.read v := by
  induction p with
  | last => cases q; exact (diff rfl).elim
  | first => cases q with
    | first => exact (diff rfl).elim
    | next => rfl
  | next _ p ih =>
    cases q with
    | first => rfl
    | next _ q => exact ih q diff v.2 x

def Slot.rebuild {names l name out} : Slot names l name out →
    Expr n Key Atom Γ l.shape → Expr n Key Atom Γ out.shape → Expr n Key Atom Γ l.shape
  | .last, _, x => x
  | .first, v, x => .pair x (.snd v)
  | .next _ p, v, x => .pair (.fst v) (p.rebuild (.snd v) x)

theorem Slot.rebuild_typed {bs : List (CoreBinding n Key)} (p : Slot names l name out)
    (e : Expr n Key Atom Γ l.shape) (x : Expr n Key Atom Γ out.shape)
    {ty t : CoreType n Key} (found : p.component ty = some t)
    (src : CoreTyping bs (erase e) (ty, emptyRow))
    (val : CoreTyping bs (erase x) (t, emptyRow)) :
    CoreTyping bs (erase (p.rebuild e x)) (ty, emptyRow) := by
  induction p generalizing ty with
  | last => exact (Option.some.inj found).symm ▸ val
  | first =>
    cases ty with
    | pair a b =>
      have h : a = t := Option.some.inj found
      subst t
      apply RecursiveEffects.Typing.pair (a := (a, emptyRow)) (b := (b, emptyRow))
      · exact val
      · exact .snd src ⟨.refl _, fun _ h => h⟩
      · exact ⟨.refl _, fun _ h => h.elim id id⟩
    | _ => contradiction
  | next _ p ih =>
    cases ty with
    | pair a b =>
      apply RecursiveEffects.Typing.pair (a := (a, emptyRow)) (b := (b, emptyRow))
      · exact .fst src ⟨.refl _, fun _ h => h⟩
      · exact ih (.snd e) x (ty := b) found (.snd src ⟨.refl _, fun _ h => h⟩) val
      · exact ⟨.refl _, fun _ h => h.elim id id⟩
    | _ => contradiction

variable [DecidableEq Key]

theorem Slot.eval_rebuild (p : Slot names l name out) (env : Env (Tree n Key Atom) Γ)
    (e : Expr n Key Atom Γ l.shape) (x : Expr n Key Atom Γ out.shape)
    (v : Value n Key Atom l.shape) (w : Value n Key Atom out.shape)
    (src : eval env e = .pure v) (val : eval env x = .pure w) :
    eval env (p.rebuild e x) = .pure (p.replace v w) := by
  induction p with
  | last => exact val
  | first => simp only [rebuild,replace,eval,val,Computation.bind]; erw [src]; rfl
  | next _ p ih =>
    have tail := ih (.snd e) x v.2 w (by simp only [eval]; erw [src]; rfl) val
    simp only [rebuild,replace,eval]; erw [src,tail];rfl

def Slot.update (p : Slot names l name out) (e : Expr n Key Atom Γ l.shape)
    (x : Expr n Key Atom Γ out.shape) : Expr n Key Atom Γ l.shape :=
  .letE x (.letE (StrictApplication.rename (fun v => .there v) e)
    (p.rebuild (.var .here) (.var (.there .here))))

theorem Slot.eval_update (p : Slot names l name out) (env : Env (Tree n Key Atom) Γ)
    (e : Expr n Key Atom Γ l.shape) (x : Expr n Key Atom Γ out.shape) :
    eval env (p.update e x) = (eval env x).bind fun w =>
      (eval env e).bind fun v => .pure (p.replace v w) := by
  simp only [update,eval,StrictApplication.eval_rename,StrictApplication.pull_there_cons]
  apply congrArg (Computation.bind (eval env x))
  funext w
  apply congrArg (Computation.bind (eval env e))
  funext v
  exact p.eval_rebuild _ _ _ v w rfl rfl

theorem Slot.update_sound (p : Slot names l name out) (ctx : SchemeEnv Key (Fin n) α)
    (e : Expr n Key Atom Γ l.shape) (x : Expr n Key Atom Γ out.shape)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key) (env : Env (Tree n Key Atom) Γ) (depth : Nat)
    (ok : Instance (UnifiedInference.infer ctx (.last (p.update e x))) ρ c)
    (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth ((eval env x).bind fun w =>
      (eval env e).bind fun v => .pure (p.replace v w)) := by
  rw [← p.eval_update]
  exact UnifiedInference.sound ctx (.last (p.update e x)) ρ c env depth ok inputs

end Yulang.UnifiedInference.FieldInference
