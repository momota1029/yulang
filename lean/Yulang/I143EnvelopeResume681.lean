import Yulang.I143EnvelopeRewrite681

/-! Wire the exact elimination to a separate entry that starts from
the actual C680 outcome. Only complete checked coverage can remove a
residual or justify a new rejection. Prior frozen entries stay intact. -/
namespace Yulang.I143.C681.EnvelopeResume

open Yulang.I143.C679
open Yulang.I143.C680
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectClauseNormalisation (normalise normalise_exact)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open SymbolicResume (certificate dense finish finish_members)

variable {s : Nat}
abbrev F (s : Nat) := Formula s (Option Empty)

def prepare (f : F s) : F s :=
  EnvelopeRewrite.pass f

theorem prepare_exact (f : F s) (e : Option Empty → Computation) :
    (prepare f).Holds e ↔ f.Holds e :=
  EnvelopeRewrite.pass_exact inferInstance f e

def proceed (f : F s) : Outcome s :=
  let q := prepare f
  match normalise q with
  | none => .deferred q
  | some cs => if certificate cs then finish cs else .deferred q

def inspect (f : F s) : Bool :=
  match normalise (prepare f) with
  | none => false
  | some cs => certificate cs

def prior (i : Input s) : Outcome s := RepeatedResidual.resume i

def resume (i : Input s) : Outcome s :=
  match prior i with
  | .deferred f => proceed f
  | actual => actual

def check (i : Input s) : Bool :=
  match prior i with
  | .deferred f => inspect f
  | _ => false

private theorem prior_sound (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (mem : a ∈ (prior i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) :=
  RepeatedResidual.resume_sound i ok a mem rows values

private theorem prior_pending (i : Input s) (f : F s) (pending : prior i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  RepeatedResidual.resume_pending i f pending out

private theorem prior_rejected (i : Input s) (rejected : prior i = .rejected) :
    ¬ ∃ out, Declarative i out :=
  RepeatedResidual.rejected_sound i rejected

attribute [local irreducible] prepare prior

theorem models_of_member (f : F s) (a : Alternative s)
    (mem : a ∈ (proceed f).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    f.Holds (extend Empty.elim (a.instantiate rows values)) := by
  unfold proceed at mem
  dsimp only at mem
  split at mem
  · simp [Outcome.alternatives] at mem
  · rename_i cs norm
    split at mem
    · rw [finish_members] at mem
      obtain ⟨d,md,selected⟩ := List.mem_flatMap.mp mem
      obtain ⟨base,there,rfl⟩ := List.mem_map.mp md
      let result := a.instantiate rows values
      let e := extend Empty.elim result
      have h : (DenseClauses.compact base).Satisfiable e :=
        (Yulang.I141.C676.solve_clause_members_model _ _ selected rows values).2
      have q := (normalise_exact (prepare f) cs norm e).mp
        ⟨base,there,(DenseClauses.compact_exact base e).mp h⟩
      exact (prepare_exact f e).mp q
    · simp [Outcome.alternatives] at mem

theorem sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (member : a ∈ (resume i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  cases previous : prior i with
  | malformedDeclarations | rejected => simp [previous,Outcome.alternatives] at member
  | inferred _ => exact prior_sound i ok a (by simpa only [previous] using member) rows values
  | deferred f =>
    exact (prior_pending i f previous _).mp
      (models_of_member f a (by simpa only [previous] using member) rows values)

theorem step_pending (f g : F s) (pending : proceed f = .deferred g)
    (e : Option Empty → Computation) : g.Holds e ↔ f.Holds e := by
  unfold proceed at pending
  dsimp only at pending
  split at pending
  · cases pending; exact prepare_exact f e
  · split at pending
    · unfold finish at pending; split at pending <;> contradiction
    · cases pending; exact prepare_exact f e

theorem pending_exact (i : Input s) (f : F s) (pending : resume i = .deferred f)
    (out : Computation) : f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  cases previous : prior i with
  | malformedDeclarations | rejected | inferred _ => simp [previous] at pending
  | deferred previousBody =>
    exact (step_pending previousBody f (by simpa only [previous] using pending) _).trans
      (prior_pending i previousBody previous out)

private theorem finish_readback (f : F s) (cs : List (Clause s (Option Empty)))
    (normal : normalise (prepare f) = some cs) (valid : certificate cs = true)
    (out : Computation) (holds : f.Holds (extend Empty.elim out)) :
    ∃ a ∈ (finish cs).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  let e := extend Empty.elim out
  obtain ⟨c,mem,model⟩ := (normalise_exact (prepare f) cs normal e).mpr ((prepare_exact f e).mpr holds)
  have found : DenseClauses.compact c ∈ dense cs := List.mem_map.mpr ⟨c,mem,rfl⟩
  obtain ⟨a,known,rows,values,eq⟩ := CertifiedRigid.checked_readback _
    (List.all_eq_true.mp valid _ found) out ((DenseClauses.compact_exact _ _).mpr model)
  rw [finish_members]
  exact ⟨a,List.mem_flatMap.mpr ⟨_,found,known⟩,rows,values,eq⟩

theorem inspect_readback (f : F s) (valid : inspect f = true) (out : Computation)
    (holds : f.Holds (extend Empty.elim out)) :
    ∃ a ∈ (proceed f).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  unfold inspect at valid
  split at valid
  · contradiction
  · rename_i cs norm
    have same : proceed f = finish cs := by
      simp only [proceed,norm,valid,ite_true]
    rw [same]
    exact finish_readback f cs norm valid out holds

theorem step_rejection (f : F s) (rejected : proceed f = .rejected)
    (out : Computation) : ¬ f.Holds (extend Empty.elim out) := by
  intro holds
  unfold proceed at rejected
  dsimp only at rejected
  split at rejected
  · contradiction
  · rename_i cs norm
    split at rejected
    · rename_i valid
      obtain ⟨a,found,_,_,_⟩ := finish_readback f cs norm valid out holds
      simp [rejected,Outcome.alternatives] at found
    · contradiction

theorem readback (i : Input s) (valid : check i = true) (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  unfold check at valid
  split at valid
  next f old =>
    unfold inspect at valid
    split at valid
    · contradiction
    · rename_i cs norm
      have same : resume i = finish cs := by
        unfold resume
        rw [old]
        simp only [proceed,norm,valid,ite_true]
      rw [same]
      exact finish_readback f cs norm valid out ((prior_pending i f old out).mpr typed)
  next => contradiction

theorem rejected_sound (i : Input s) (reject : resume i = .rejected) : ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  unfold resume at reject
  cases prev : prior i with
  | malformedDeclarations | inferred _ => simp [prev] at reject
  | rejected => exact prior_rejected i prev ⟨out,typed⟩
  | deferred f =>
    simp only [prev] at reject
    unfold proceed at reject
    dsimp only at reject
    split at reject
    · contradiction
    · rename_i cs norm
      split at reject
      · rename_i valid
        obtain ⟨a,shown,_,_,_⟩ :=
          finish_readback f cs norm valid out ((prior_pending i f prev out).mpr typed)
        simp [reject,Outcome.alternatives] at shown
      · contradiction

end Yulang.I143.C681.EnvelopeResume
