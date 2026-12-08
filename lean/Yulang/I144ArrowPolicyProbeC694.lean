import Yulang.I144ArrowSampleCoverC694

namespace Yulang.I144.C694.ArrowCover
open Prod
open Core.PresenceGeneration (TyTerm RowTerm)
open C693.GenericFamily
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (localEnv Computation)
open ProductCover (Locals evalAt OutputView)
open C690.HandlerComposition (operation)
open ProjectionPath (Least)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

structure Samples (t : TyTerm (Empty ⊕ Fin m)) where
  high : Locals m
  low : Locals m
  complete : ∀ target, (∀ l, Common.Subtype (evalAt t l) target) ↔
    Common.Subtype (evalAt t high) target ∧ Common.Subtype (evalAt t low) target

def flags (a : TyTerm (Empty ⊕ Fin m)) (positive : Bool) (j : Fin m) :=
  wantsHigh (Sum.elim Empty.elim fun i => decide (i = j)) positive a

theorem bound (a : TyTerm (Empty ⊕ Fin m)) (positive : Bool)
    (h : tests (extendFlags (flags a positive)) positive a = true) (l : Locals m) :
    Direction positive (evalAt a l) (evalAt a (extreme (flags a positive))) :=
  from_variance a (extendFlags (flags a positive)) (localEnv Empty.elim l)
    (localEnv Empty.elim (extreme (flags a positive))) (extremal_types (flags a positive) l)
    (locals_rows_equal _ _) positive h

theorem eval_arrow (a b : TyTerm (Empty ⊕ Fin m)) (ri ro : RowTerm (Empty ⊕ Fin m))
    (l : Locals m) :
    evalAt (.arrow a ri b ro) l = Common.arrow (evalAt a l) Common.rowEmpty (evalAt b l) Common.rowEmpty := by
  unfold evalAt
  simp only [TyTerm.eval,Envelope.arrow_rows_are_empty _ _ (Envelope.local_rows l)]
  rfl

def quote (t : TyTerm (Empty ⊕ Fin m)) : Option (Samples t) :=
  match t with
  | .arrow a ri b ro =>
    if ha : tests (extendFlags (flags a false)) false a = true then
      if hb : tests (extendFlags (flags b true)) true b = true then
        some ⟨extreme (flags b true),extreme (flags a false),fun out => by
          constructor
          · intro all
            exact ⟨all _,all _⟩
          · rintro ⟨h1,h2⟩ l
            let property := fun t : Common.Ty => Common.Subtype t out
            have topProof := Eq.mp (congrArg property (eval_arrow a b ri ro (extreme (flags b true)))) h1
            have bottomProof := Eq.mp (congrArg property (eval_arrow a b ri ro (extreme (flags a false)))) h2
            have positive := (arrow_extrema (evalAt a) (evalAt b) _ _ (bound a false ha)
              (bound b true hb) Common.rowEmpty Common.rowEmpty out).mpr ⟨topProof,bottomProof⟩ l
            exact Eq.mpr (congrArg property (eval_arrow a b ri ro l)) positive⟩
      else none
    else none
  | _ => none

def make {table : List (Decl n)} (r : Decl n) (t u : TyTerm (Empty ⊕ Fin r.locals))
    (arm : Resolved s) (view : OutputView t s arm u) (native : r.arg = .authored t)
    (samples : Samples u) : FiniteCover.Cover table r arm :=
  let choose (i : Fin 2) := Fin.cases samples.high (fun _ => samples.low) i
  ⟨1,choose,fun v Γ act out => by
    have exact (l : Locals r.locals) :
        Least (semantics table v) (operation Γ (r.interpret v) l act) arm.embed (pure (evalAt u l)) :=
      view.meaning _ _ l (by simp [operation,Decl.interpret,native,Centre.eval,evalAt])
    constructor
    · intro all l
      apply (exact l out).mpr
      exact ⟨(samples.complete out.1).mpr
        ⟨((exact (choose 0) out).mp (all 0)).1,((exact (choose 1) out).mp (all 1)).1⟩ l,
        Common.rowEmpty_le _⟩
    · intro all j
      exact all (choose j)⟩

def discover {table : List (Decl n)} (r : Decl n) (arm : Resolved s) :
    Option (FiniteCover.Cover table r arm) :=
  match a : r.arg with
  | .authored t => do
    let view ← ProductCover.read t arm
    let samples ← quote view.1
    return make r t view.1 arm view.2 a samples
  | _ => none

end Yulang.I144.C694.ArrowCover
