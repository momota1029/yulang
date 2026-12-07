import Yulang.I143NotJustLeastWitness689

/-! Work-only safeguard for unsupported legacy grammar. If the frozen
solver says rejected while its selected normalized clauses contain a
type position outside its certified child grammar, keep the exact source
residual rather than committing to rejection. No unproven alternative
is emitted, and the frozen implementation is unchanged. -/
namespace Yulang.I143.C689.UnsupportedGrammar
open Yulang.I143.C687
open Yulang.I142.C677 (Input Declarative raw infer)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

def childrenSupported : PresenceNormalForm.Atom α → Bool
  | .tyLe lower upper => PresenceGeneratedChildGrammar.lower lower && PresenceGeneratedChildGrammar.upper upper
  | .rowLe _ _ => true

def selected (i : Input s) : Option (List (CommonEffectClauses.Clause s (Option Empty))) :=
  let initial := Yulang.I141.C675.eraseZeroUniversals (raw i)
  match CommonEffectClauseNormalisation.normalise initial with
  | some clauses => some clauses
  | none => CommonEffectClauseNormalisation.normalise (CommonEffectPreparedGeneration.prepare initial)

def unsupported (i : Input s) : Bool :=
  match selected i with
  | none => false
  | some claims => claims.any fun c =>
    (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack c)).any fun a => !(childrenSupported a)

def run (i : Input s) : Outcome s :=
  match infer i with
  | .rejected => if unsupported i then .deferred (raw i) else .rejected
  | prior => prior

theorem alternatives_unchanged (i : Input s) :
    (run i).alternatives = (infer i).alternatives := by
  cases h : infer i with
  | rejected => cases off : unsupported i <;> simp [run,h,off,Outcome.alternatives]
  | _ => simp [run,h]

theorem supported_rejection_unchanged (i : Input s) (safe : unsupported i = false) :
    run i = infer i := by
  cases h : infer i <;> simp [run,h,safe]

theorem actual_deferral (i : Input s) (bad : unsupported i = true) (h : infer i = .rejected) :
    run i = .deferred (raw i) := by simp [run,h,bad]

theorem returned_unchanged_if_supported (i : Input s) (a : List (Yulang.I141.C675.Alternative s))
    (h : infer i = .inferred a) : run i = .inferred a := by simp [run,h]

theorem residual_exact (i : Input s) (f : C681.EnvelopeResume.F s)
    (h : run i = .deferred f) (c : Computation) :
    f.Holds (extend Empty.elim c) ↔ Declarative i c := by
  cases before : infer i with
  | malformedDeclarations => simp [run,before] at h
  | inferred _ => simp [run,before] at h
  | deferred core =>
    have same : core = f := by simpa [run,before] using h
    subst f
    exact C678.actualDeferred_exact i core before c
  | rejected =>
    cases status : unsupported i with
    | false => simp [run,before,status] at h
    | true =>
      have same : raw i = f := by simpa [run,before,status] using h
      subst f
      exact Yulang.I142.C677.raw_models_exact142 i c

theorem sound (i : Input s) (ad : i.Admissible) (a : Yulang.I141.C675.Alternative s)
    (mem : a ∈ (run i).alternatives) (r : a.RParameters) (v : a.VParameters) :
    Declarative i (a.instantiate r v) := by
  rw [alternatives_unchanged] at mem
  exact Yulang.I142.C677.resolved_recursive_core_sound142 s i ad a mem r v

end Yulang.I143.C689.UnsupportedGrammar
