import Yulang.DemandResolve

/-!
# A necessary constraint independent of all computation choices

Even an unused operand of an application and the body of a lambda
checked against top must have typings. No future row or type witness
can supply an absent lexical slot.
-/
namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}

/-- Check availability of lexical slots, short-circuiting at a missing
slot. The operation arm introduces the payload and the resumption. -/
def inScope : Nat → Expr Op K (Fin d) → Bool
  | n, .var i => decide (i < n)
  | _, .lit _ | _, .emptyRecord => true
  | n, .lam e => inScope (n+1) e
  | n, .letE x y => inScope n x && inScope (n+1) y
  | n, .app x y | n, .pair x y | n, .record _ x y | n, .recordDefault _ x y =>
      inScope n x && inScope n y
  | n, .fst x | n, .snd x | n, .field _ x | n, .variant _ x
  | n, .request _ x | n, .boundary _ x => inScope n x
  | n, .branch x y z => inScope n x && inScope n y && inScope n z
  | n, .handler _ x y z => inScope n x && inScope (n+1) y && inScope (n+2) z

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {e : Expr Op K (Fin d)} {a : Comp (model d K)}

theorem scope_required (h : Typing (model d K) (rowView d K) s Γ e a) :
    inScope Γ.length e = true := by
  induction h using Typing.rec (motive_2 := fun _ _ _ => True) with
  | var found _ _ =>
    rw [inScope, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp found).choose
  | _ => simp_all only [inScope, List.length_cons, Bool.and_self]

end Yulang.Demand
