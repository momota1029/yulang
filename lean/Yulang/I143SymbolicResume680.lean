import Yulang.I143CapturedUpper680
import Yulang.I143CompareHeads680
import Yulang.I143CombinedResume679

/-! A separately named exact continuation of the *actual* C679 outcome.
Literal upper comparisons become ordinary certified clauses only after
all remaining obligations are covered by the existing checked solver.
Failure returns an exact residual, not a fabricated rejection or a
partly validated alternative. -/
namespace Yulang.I143.C680.SymbolicResume
open Yulang.I143.C679
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome solveClause)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open CommonEffectClauseNormalisation (normalise normalise_exact)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat} {α : Type}

def prepare [DecidableEq α] (f : Formula s α) : Formula s α :=
  CompareHeads.pass (ComputationUpper.pass (CapturedBounds.pass
    (CompareHeads.pass (CapturedUpper.linked f))))

theorem prepare_exact [DecidableEq α] (f : Formula s α) (e : α → Computation) :
    (prepare f).Holds e ↔ f.Holds e :=
  (CompareHeads.pass_exact inferInstance _ e).trans
    ((ComputationUpper.pass_exact _ e).trans ((CapturedBounds.pass_exact _ e).trans
      ((CompareHeads.pass_exact inferInstance _ e).trans (CapturedUpper.linked_exact f e))))

def dense (cs : List (Clause s (Option Empty))) := cs.map DenseClauses.compact

def certificate (cs : List (Clause s (Option Empty))) : Bool := (dense cs).all CertifiedRigid.checked

def finish (cs : List (Clause s (Option Empty))) : Outcome s :=
  match (dense cs).flatMap solveClause with
  | [] => .rejected
  | first :: more => .inferred (first :: more)

theorem finish_members (cs : List (Clause s (Option Empty))) :
    (finish cs).alternatives = (dense cs).flatMap solveClause := by
  unfold finish
  split <;> simp_all [Outcome.alternatives]

def resume (i : Input s) : Outcome s :=
  match Combined.resume i with
  | .deferred raw =>
    let stage := prepare raw
    match normalise stage with
    | none => .deferred stage
    | some cs => if certificate cs then finish cs else .deferred stage
  | actual => actual

def check (i : Input s) : Bool :=
  match Combined.resume i with
  | .deferred raw =>
    match normalise (prepare raw) with
    | none => false
    | some cs => certificate cs
  | _ => false

theorem resume_sound (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (found : a ∈ (resume i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at found
  cases step : Combined.resume i with
  | malformedDeclarations | rejected => simp [step,Outcome.alternatives] at found
  | inferred as =>
    exact Combined.resume_sound i ok a (by simpa only [step] using found) rows values
  | deferred raw =>
    simp only [step] at found
    split at found
    · simp [Outcome.alternatives] at found
    · rename_i cs norm
      split at found
      · rw [finish_members] at found
        obtain ⟨c,hc,ret⟩ := List.mem_flatMap.mp found
        obtain ⟨base,hm,rfl⟩ := List.mem_map.mp hc
        let e := extend Empty.elim (a.instantiate rows values)
        have rawModel := (prepare_exact raw e).mp
          ((normalise_exact _ _ norm e).mp
            ⟨base,hm,(DenseClauses.compact_exact _ _).mp
              (Yulang.I141.C676.solve_clause_members_model _ _ ret rows values).2⟩)
        exact (Combined.pending_exact i raw step _).mp rawModel
      · simp [Outcome.alternatives] at found

theorem pending_exact (i : Input s) (f : Formula s (Option Empty)) (pending : resume i = .deferred f)
    (out : Computation) : f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  cases step : Combined.resume i with
  | malformedDeclarations | rejected | inferred _ => simp [step] at pending
  | deferred raw =>
    simp only [step] at pending
    have model := (prepare_exact raw (extend Empty.elim out)).trans
      (Combined.pending_exact i raw step out)
    split at pending
    · cases pending
      exact model
    · split at pending
      · unfold finish at pending
        split at pending <;> contradiction
      · cases pending
        exact model

theorem check_readback (i : Input s) (valid : check i = true) (out : Computation)
    (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  unfold check at valid
  split at valid
  next raw step =>
    split at valid
    · contradiction
    · rename_i cs norm
      have stageModel := (prepare_exact raw _).mpr ((Combined.pending_exact i raw step out).mpr typed)
      obtain ⟨c,mem,holds⟩ := (normalise_exact _ _ norm _).mpr stageModel
      have denseMem : DenseClauses.compact c ∈ dense cs := List.mem_map.mpr ⟨c,mem,rfl⟩
      have usable := List.all_eq_true.mp valid _ denseMem
      obtain ⟨a,ret,rows,values,eq⟩ := CertifiedRigid.checked_readback _ usable out
        ((DenseClauses.compact_exact _ _).mpr holds)
      refine ⟨a,?_,rows,values,eq⟩
      simp only [resume,step,norm,valid,↓reduceIte,finish_members]
      exact List.mem_flatMap.mpr ⟨_,denseMem,ret⟩
  next => contradiction

theorem certified_rejection (i : Input s) (valid : check i = true) (rejected : resume i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  obtain ⟨a,found,_,_,_⟩ := check_readback i valid out typed
  simp [rejected,Outcome.alternatives] at found

end Yulang.I143.C680.SymbolicResume
