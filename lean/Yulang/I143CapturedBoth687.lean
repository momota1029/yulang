import Yulang.I143FixedSend687

/-! The authored captured-let control with independent instantiations.
The same outer monomorphic f is present in both local uses of run. -/
namespace Yulang.I143.C687.CapturedBoth
open Common (Ty Row rowLe rowJoin rowEmpty)
open CommonEffectRecursiveSource (Expr Typing Binding)
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (Comp extend)
open C680.FreeAxisFamily (row)
open C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative infer)

def flip : Nat := 102
def other : Nat := 103
def declaration (k : Nat) : Declaration Empty := ⟨0,k,[],.base .unit,.base .unit⟩
def sig (k : Nat) := CommonEffectDeclarationInterpretation.interpret Empty.elim (declaration k)
def signatures := [sig flip,sig other]
def unit : Ty := .base .unit
def pairUnit : Ty := Common.pair unit unit

def thunk (r : Row) : Computation := pure (Common.arrow unit rowEmpty unit r)
def runResult (captured fresh : Row) : Computation := (pairUnit,rowJoin captured fresh)
def runValue (captured fresh : Row) : Computation :=
  pure (Comp.arrow Common.model (thunk fresh) (runResult captured fresh))
def closure (captured fresh : Row) : Computation :=
  pure (Comp.arrow Common.model (pure unit) (runResult captured fresh))

def runAST : Resolved 1 := .lam (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit)))
def useAST (index : Nat) : Resolved 1 :=
  .lam (.app (.var 1) (.lam (.request index (.lit .unit))))

def both : Resolved 1 := .lam (.letE runAST (.pair (useAST 0) (useAST 1)))
def input : Input 1 := ⟨[declaration flip,declaration other],[],both⟩

def outerEnv (r : Row) : List (Binding 1) := [.mono (thunk r)]
def capturedEnv (r : Row) : List (Binding 1) :=
  .poly runAST.embed (outerEnv r) :: outerEnv r

def pairOut (captured : Row) : Computation :=
  pure (Common.pair (closure captured (row flip)).1 (closure captured (row other)).1)

def witnessed (captured : Row) : Computation :=
  pure (Comp.arrow Common.model (thunk captured) (pairOut captured))

theorem unit_apply {Γ : List (Binding 1)} {i : Nat} (r : Row)
    (look : Γ[i]? = some (.mono (thunk r))) :
    Typing signatures Γ (.app (.var i) (.lit .unit)) (unit,r) := by
  refine .app (a := pure unit) (b := (unit,r)) (ef := rowEmpty)
    (.var look (.mono (comp_refl _))) (.lit (comp_refl _)) ?_
  exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem run_at (captured fresh : Row) :
    Typing signatures (outerEnv captured) runAST.embed (runValue captured fresh) := by
  refine .lam (a := thunk fresh) (b := runResult captured fresh) ?_ (comp_refl _)
  exact .pair (unit_apply captured rfl) (unit_apply fresh rfl) (comp_refl _)

theorem gets {Γ : List (Binding 1)} (i k : Nat) (find : signatures[i]? = some (sig k)) :
    Typing signatures Γ (.lam (.request i (.lit .unit))) (thunk (row k)) := by
  refine .lam (a := pure unit) (b := (unit,row k)) ?_ (comp_refl _)
  refine .request (signature := sig k) (locals := fun _ => .top) (payloadRow := rowEmpty)
    find (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  exact fun _ h => h.elim False.elim (fun y => y.elim id False.elim)

theorem use_at (captured : Row) (i k : Nat) (lookup : signatures[i]? = some (sig k)) :
    Typing signatures (capturedEnv captured) (useAST i).embed (closure captured (row k)) := by
  refine .lam (a := pure unit) (b := runResult captured (row k)) ?_ (comp_refl _)
  refine .app (a := thunk (row k)) (b := runResult captured (row k)) (ef := rowEmpty)
    (.var rfl (.poly (run_at captured (row k)) (Common.rowEmpty_le _))) (gets i k lookup) ?_
  exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem innermost (captured : Row) : Typing signatures (capturedEnv captured)
    (Resolved.pair (useAST 0) (useAST 1)).embed (pairOut captured) := by
  refine .pair (use_at captured 0 flip rfl) (use_at captured 1 other rfl) ?_
  exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩

theorem two_uses (captured : Row) : Declarative input (witnessed captured) := by
  change Typing signatures [] both.embed (witnessed captured)
  refine .lam (a := thunk captured) (b := pairOut captured) ?_ (comp_refl _)
  exact .letValue (a := (runValue captured rowEmpty).1) rfl (run_at captured rowEmpty) (innermost captured)

theorem generated_contains (captured : Row) :
    (Yulang.I142.C677.raw input).Holds (extend Empty.elim (witnessed captured)) :=
  (Yulang.I142.C677.raw_models_exact142 input _).mpr (two_uses captured)

theorem keeps_captured (captured : Row) (p : Common.Occurrence) (seen : captured p) :
    (runResult captured (row flip)).2 p ∧ (runResult captured (row other)).2 p :=
  ⟨Or.inl seen,Or.inl seen⟩

theorem still_separate_when_fresh (captured : Row) (p : Common.Occurrence)
    (own : ¬ captured p) :
    (runResult captured (row flip)).2 p ↔ row flip p :=
  ⟨fun seen => seen.elim (fun h => False.elim (own h)) id,Or.inr⟩

end Yulang.I143.C687.CapturedBoth
