import Yulang.I143AxisResume680
import Yulang.CommonEffectPreparedGeneration

/-! The frozen executable can reject after normalizing to an uncertified
clause. Recheck only an observed rejection using independent exactness
of raw generation. If the actual clauses have no coverage certificate,
return an exact residual rather than treating absence as untypability.
No changes to a prior entry or acceptance of an ill-formed table. -/
namespace Yulang.I143.C680.RecheckReject
open Yulang.I143.C679
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I141.C675 (Alternative Outcome solveClause eraseZeroUniversals)
open Core.PresenceGeneration (extend)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise normalise_exact)
open CommonEffectClauses (Clause)
open CommonEffectFormula (Formula)
open SymbolicResume (certificate dense finish finish_members)

variable {s : Nat}

def prepare (i : Input s) : Formula s (Option Empty) :=
  AxisResume.prepare (MultiRigidTrial.prepare
    (CommonEffectPreparedGeneration.prepare (eraseZeroUniversals (raw i))))

theorem prepare_exact (i : Input s) (out : Computation) :
    (prepare i).Holds (extend Empty.elim out) ↔ Declarative i out :=
  (AxisResume.prepare_exact _ _).trans ((MultiRigidTrial.prepare_exact _ out).trans
    ((CommonEffectPreparedGeneration.prepare_exact _ _).trans
      ((Yulang.I141.C676.erase_zero_universals_exact _ _).trans
        (Yulang.I142.C677.raw_models_exact142 i out))))

attribute [local irreducible] prepare

def retry (i : Input s) : Outcome s :=
  let f := prepare i
  match normalise f with
  | none => .deferred f
  | some cs => if certificate cs then finish cs else .deferred f

def ancestor (i : Input s) : Outcome s := AxisResume.resume i

private theorem ancestor_sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (member : a ∈ (ancestor i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  ResidualStage.resume_sound (AxisResume.stage s) i ok a member rows values

private theorem ancestor_pending (i : Input s) (f : Formula s (Option Empty))
    (pending : ancestor i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  ResidualStage.pending_exact (AxisResume.stage s) i f pending out

attribute [local irreducible] ancestor

def resume (i : Input s) : Outcome s :=
  match ancestor i with
  | .rejected => retry i
  | actual => actual

def check (i : Input s) : Bool :=
  match ancestor i with
  | .rejected =>
    match normalise (prepare i) with
    | none => false
    | some cs => certificate cs
  | _ => false

private theorem retry_sound (i : Input s) (a : Alternative s)
    (member : a ∈ (retry i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold retry at member
  dsimp only at member
  split at member
  · simp [Outcome.alternatives] at member
  · rename_i cs normal
    split at member
    · rw [finish_members] at member
      obtain ⟨c,hc,ret⟩ := List.mem_flatMap.mp member
      obtain ⟨base,found,rfl⟩ := List.mem_map.mp hc
      let result := a.instantiate rows values
      let env := extend Empty.elim result
      have hc : (DenseClauses.compact base).Satisfiable env :=
        (Yulang.I141.C676.solve_clause_members_model _ _ ret rows values).2
      have models : base.Satisfiable env := (DenseClauses.compact_exact base env).mp hc
      have all : (prepare i).Holds env :=
        (normalise_exact (prepare i) cs normal env).mp ⟨base,found,models⟩
      exact (prepare_exact i result).mp all
    · simp [Outcome.alternatives] at member

theorem resume_sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (member : a ∈ (resume i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  cases step : ancestor i with
  | malformedDeclarations | deferred _ => simp [step,Outcome.alternatives] at member
  | rejected => exact retry_sound i a (by simpa only [step] using member) rows values
  | inferred _ =>
    exact ancestor_sound i ok a (by simpa only [step] using member) rows values

private theorem retry_pending (i : Input s) (f : Formula s (Option Empty))
    (pending : retry i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold retry at pending
  dsimp only at pending
  split at pending
  · cases pending
    exact prepare_exact i out
  · split at pending
    · unfold finish at pending
      split at pending <;> contradiction
    · cases pending
      exact prepare_exact i out

theorem pending_exact (i : Input s) (f : Formula s (Option Empty))
    (pending : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  cases step : ancestor i with
  | malformedDeclarations | inferred _ => simp [step] at pending
  | rejected => exact retry_pending i f (by simpa only [step] using pending) out
  | deferred _ => exact ancestor_pending i f (by simpa only [step] using pending) out

private theorem finish_readback (i : Input s) (cs : List (Clause s (Option Empty)))
    (normal : normalise (prepare i) = some cs) (valid : certificate cs = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (finish cs).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  have q := (prepare_exact i out).mpr typed
  obtain ⟨c,mem,model⟩ := (normalise_exact (prepare i) cs normal (extend Empty.elim out)).mpr q
  have denseMem : DenseClauses.compact c ∈ dense cs := List.mem_map.mpr ⟨c,mem,rfl⟩
  obtain ⟨a,found,rows,values,eq⟩ := CertifiedRigid.checked_readback _
    (List.all_eq_true.mp valid _ denseMem) out ((DenseClauses.compact_exact _ _).mpr model)
  rw [finish_members]
  exact ⟨a,List.mem_flatMap.mpr ⟨_,denseMem,found⟩,rows,values,eq⟩

theorem check_readback (i : Input s) (valid : check i = true) (out : Computation)
    (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  unfold check at valid
  split at valid
  next branch =>
    split at valid
    · contradiction
    · rename_i cs normal
      have eq : resume i = finish cs := by
        unfold resume
        rw [branch]
        unfold retry
        dsimp only
        rw [normal]
        exact ite_eq_left valid
      rw [eq]
      exact finish_readback i cs normal valid out typed
  next => contradiction

/-- This is not conditional on a supplied solver certificate. By
construction every possible final rejection has checked coverage. -/
theorem rejected_sound (i : Input s) (rejected : resume i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  unfold resume at rejected
  cases step : ancestor i with
  | malformedDeclarations | inferred _ | deferred _ => simp [step] at rejected
  | rejected =>
    simp only [step] at rejected
    unfold retry at rejected
    dsimp only at rejected
    split at rejected
    · contradiction
    · rename_i cs normal
      split at rejected
      · rename_i usable
        obtain ⟨a,member,_,_,_⟩ := finish_readback i cs normal usable out typed
        simp [rejected,Outcome.alternatives] at member
      · contradiction

end Yulang.I143.C680.RecheckReject
