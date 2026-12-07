import Yulang.I143RecheckReject680

/-! A conservative second exit from an exact residual. A clause may
contain a literal rigid contradiction even though its other atoms
are outside the complete-worklist grammar. Discard no model unless
every actual normalized clause has such an individual contradiction. -/
namespace Yulang.I143.C680.CheckedContradiction

open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Atom Clause)
open CommonEffectClauseNormalisation (normalise normalise_exact)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat} {α : Type}

def badAtom : Atom s α → Bool
  | .tyLe (.base _) .bottom => true
  | _ => false

theorem badAtom_never (a : Atom s α) (e : α → Computation) (bad : badAtom a = true) :
    ¬ a.Holds e := by
  unfold badAtom at bad
  split at bad
  next b =>
    change ¬ Common.Subtype (.base b) .bottom
    exact CommonRigidHeadInspection.rigid_mismatch rfl rfl
      (by intro x; cases x) (by decide) (by intro x; cases x)
  next => contradiction

def badClause (c : Clause s α) : Bool := c.atoms.any badAtom

theorem badClause_never (c : Clause s α) (e : α → Computation) (bad : badClause c = true) :
    ¬ c.Satisfiable e := by
  intro ⟨values,all⟩
  obtain ⟨a,member,no⟩ := List.any_eq_true.mp bad
  exact badAtom_never a _ no (all a member)

def ready (f : Formula s α) : Bool :=
  match normalise f with
  | none => false
  | some cs => cs.all badClause

theorem ready_never (f : Formula s α) (e : α → Computation) (proof : ready f = true) :
    ¬ f.Holds e := by
  intro holds
  unfold ready at proof
  split at proof
  · contradiction
  · rename_i cs normal
    obtain ⟨c,member,model⟩ := (normalise_exact f cs normal e).mpr holds
    exact badClause_never c e (List.all_eq_true.mp proof c member) model

def finalise (o : Outcome s) : Outcome s :=
  match o with
  | .deferred f => if ready f then .rejected else o
  | _ => o

theorem finalise_alternatives (o : Outcome s) : (finalise o).alternatives = o.alternatives := by
  cases o <;> simp [finalise]
  next f => split <;> rfl

def resume (i : Input s) : Outcome s := finalise (RecheckReject.resume i)

theorem resume_sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (member : a ∈ (resume i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  rw [finalise_alternatives] at member
  exact RecheckReject.resume_sound i ok a member rows values

theorem finalise_pending (o : Outcome s) (f : Formula s (Option Empty))
    (h : finalise o = .deferred f) : o = .deferred f := by
  cases o <;> simp [finalise] at h
  next g =>
    by_cases yes : ready g = true
    · simp [yes] at h
    · simp [yes] at h
      exact congrArg Outcome.deferred h

theorem pending_exact (i : Input s) (f : Formula s (Option Empty))
    (pending : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out :=
  RecheckReject.pending_exact i f (finalise_pending _ _ pending) out

theorem finalise_rejected (o : Outcome s) (h : finalise o = .rejected) :
    o = .rejected ∨ (∃ f, o = .deferred f ∧ ready f = true) := by
  cases o <;> simp [finalise] at h ⊢
  next f =>
    by_cases yes : ready f = true
    · exact yes
    · simp [yes] at h

theorem rejected_sound (i : Input s) (rejected : resume i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  rcases finalise_rejected _ rejected with before | ⟨f,was,ready⟩
  · exact RecheckReject.rejected_sound i before ⟨out,typed⟩
  · exact ready_never _ _ ready ((RecheckReject.pending_exact i f was out).mpr typed)

end Yulang.I143.C680.CheckedContradiction
