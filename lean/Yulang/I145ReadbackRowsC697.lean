import Yulang.I145ReadbackArrowC697
import Yulang.RowFlowSchemes

/-! Exact readback of the positive row-flow subproblem, with capture outside
the solver. The existing finite solver eliminates only explicit local
constraints. A fixed capture, an operation head, a signed difference and a
right-hand row join must not be approximated by arbitrary free row slots. -/
namespace Yulang.I145.C697.Rows

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)

def algebra : RowFlowSchemes.Algebra Common.Row where
  empty := Common.rowEmpty
  join := Common.rowJoin
  le := Common.rowLe
  refl := Common.rowLe_refl
  trans := Common.rowLe_trans
  empty_le := Common.rowEmpty_le
  join_le_iff _ _ _ := ⟨fun up => ⟨fun i h => up i (.inl h),fun i h => up i (.inr h)⟩,
    fun ⟨u,v⟩ i h => h.elim (u i) (v i)⟩

def convert : Inference.RowTerm α → RowTerm α
  | .empty => .empty
  | .var a => .var a
  | .join a b => .join (convert a) (convert b)

theorem convert_eval (term : Inference.RowTerm α) (f : α → Computation) :
    (convert term).eval Common.model f = RowFlowSchemes.eval algebra (fun i => (f i).2) term := by
  induction term <;> simp_all [convert, RowTerm.eval, RowFlowSchemes.eval, algebra] <;> rfl

def rowSubst (scheme : RowFlowSchemes.Scheme n) (i : Cap ⊕ Fin n) : CompTerm (Cap ⊕ Fin n) :=
  match i with
  | .inl c => .var (.inl c)
  | .inr j => ⟨.var (.inr j),(convert (scheme j)).rename Sum.inr⟩

def pack (cap : Cap → Computation) (p : Fin n → Computation)
    (scheme : RowFlowSchemes.Scheme n) : Cap ⊕ Fin n → Computation :=
  Sum.elim cap (fun j => ((p j).1,RowFlowSchemes.instantiate algebra scheme (fun i => (p i).2) j))

def readback (code : CompTerm (Cap ⊕ Fin n)) (problem : RowFlowSchemes.Problem n) :
    Option (CompTerm (Cap ⊕ Fin n)) :=
  match RowFlowSchemes.solve problem with
  | .unsupported => none
  | .solved scheme => some (cleanCode (code.subst (rowSubst scheme)))

theorem eval_readback (code : CompTerm (Cap ⊕ Fin n)) (cap : Cap → Computation)
    (p : Fin n → Computation) (scheme : RowFlowSchemes.Scheme n) :
    (cleanCode (code.subst (rowSubst scheme))).eval Common.model (Sum.elim cap p) =
      code.eval Common.model (pack cap p scheme) := by
  rw [cleanCode_eval,CompTerm.eval_subst]
  congr 1
  funext i
  cases i with
  | inl c => rfl
  | inr j =>
    change ((p j).1,((convert (scheme j)).rename Sum.inr).eval Common.model (Sum.elim cap p)) =
      ((p j).1,RowFlowSchemes.instantiate algebra scheme (fun i => (p i).2) j)
    rw [RowTerm.eval_rename,convert_eval]
    rfl

theorem answer_exact (code : CompTerm (Cap ⊕ Fin n)) (problem : RowFlowSchemes.Problem n)
    (cap : Cap → Computation) (out : Computation) (answer : CompTerm (Cap ⊕ Fin n))
    (ran : readback code problem = some answer) :
    (∃ values : Fin n → Computation, RowFlowSchemes.Models algebra problem (fun i => (values i).2) ∧
      Comp.le Common.model (code.eval Common.model (Sum.elim cap values)) out) ↔
    (∃ p : Fin n → Computation, Comp.le Common.model (answer.eval Common.model (Sum.elim cap p)) out) := by
  unfold readback at ran
  split at ran
  · contradiction
  · rename_i scheme solved
    obtain rfl := Option.some.inj ran.symm
    constructor
    · rintro ⟨values,valid,below⟩
      obtain ⟨w,matchRows⟩ :=
        (RowFlowSchemes.solve_models_exact algebra problem scheme solved _).mp valid
      let parameters : Fin n → Computation := fun i => ((values i).1,w i)
      refine ⟨parameters,?_⟩
      rw [eval_readback]
      have same : pack cap parameters scheme = Sum.elim cap values := by
        funext i
        cases i with
        | inl c => rfl
        | inr j =>
          exact Prod.ext rfl (Common.rowLe_antisymm (matchRows j).1 (matchRows j).2)
      rwa [same]
    · rintro ⟨p,below⟩
      rw [eval_readback] at below
      exact ⟨fun j => pack cap p scheme (.inr j),
        RowFlowSchemes.solve_instantiates_model algebra problem scheme solved _,below⟩

theorem unsupported_readback_not_failed_typing (problem : RowFlowSchemes.Problem n)
    (code : CompTerm (Cap ⊕ Fin n)) (cap : Cap → Computation)
    (_deferred : readback code problem = none) :
    ∃ (values : Fin n → Computation) (out : Computation),
      RowFlowSchemes.Models algebra problem (fun i => (values i).2) ∧
      Comp.le Common.model (code.eval Common.model (Sum.elim cap values)) out := by
  let values : Fin n → Computation := fun _ => (.base .unit,Common.rowEmpty)
  exact ⟨values,code.eval Common.model (Sum.elim cap values),
    RowFlowSchemes.empty_assignment_models algebra problem,Yulang.I143.C679.LetEta.comp_refl _⟩

end Yulang.I145.C697.Rows
