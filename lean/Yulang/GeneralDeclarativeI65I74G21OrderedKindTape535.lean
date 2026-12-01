import Yulang.GeneralDeclarativeI65I74G21OrderedKindSite535

namespace Yulang.G21OriginalKind535
open CommonDeclaredNominalInspection (Kind Parameter Registry)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessConstructorModes357 (Environment readUse declared_mode_from_bodies)
open GeneralDeclarativeWitnessVariancePositions357 (sourced)
open CommonRoleOutermostResolver (All₂)

private theorem all2_at {A B : Type} {rel : A → B → Prop} {as bs}
    (xs : All₂ rel as bs) (i : Nat) {b : B} (hb : bs[i]? = some b) :
    ∃ a, as[i]? = some a ∧ rel a b := by
  induction xs generalizing i with
  | nil => simp at hb
  | cons head tail ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj hb
      cases eq
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i hb

theorem mode_evidence_recovers_original_formal_at_same_ordinal {e table key arity site}
    (r : ModeEvidence e table key arity site) :
    ∃ h ∈ e.bodies.headers, h.name = key ∧ ∃ a,
      h.written[site.ordinal]? = some a ∧ sourced e.graph.program a site.parameter := by
  have h := r.use.sourced
  rw [r.decoded] at h
  obtain ⟨header,member,keyEq,prs⟩ := declared_mode_from_bodies h
  obtain ⟨a,found,evidence⟩ := all2_at prs site.ordinal r.ordinal
  exact ⟨header,member,keyEq,a,found,evidence⟩

def authenticLayout (e : Environment) (table : Registry) (key arity : Nat) : Bool :=
  match readUse e key arity with
  | some u =>
    match u.mode with
    | .declared ps => decide (table[key]? = some ps)
    | _ => false
  | none => false

def checkTape (e : Environment) (table : Registry) (key arity : Nat)
    (left right : Endpoint Nat) (tape : List Site) : Bool :=
  authenticLayout e table key arity && actualArity key arity left && actualArity key arity right &&
    decide (tape.map Site.ordinal = List.range arity) &&
    tape.all (checkSite e table key arity left right)

theorem check_tape_exact {e table key arity left right tape} :
    checkTape e table key arity left right tape = true ↔
      authenticLayout e table key arity = true ∧ actualArity key arity left = true ∧
      actualArity key arity right = true ∧ tape.map Site.ordinal = List.range arity ∧
      ∀ s ∈ tape, checkSite e table key arity left right s = true := by
  simp [checkTape,List.all_eq_true,and_assoc]

theorem checked_tape_has_exact_length {e table key arity left right tape}
    (ok : checkTape e table key arity left right tape = true) : tape.length = arity := by
  have h := congrArg List.length (check_tape_exact.mp ok).2.2.2.1
  simpa using h

theorem checked_tape_recovers_each_authored_formal {e table key arity left right tape}
    (ok : checkTape e table key arity left right tape = true) (s : Site) (mem : s ∈ tape) :
    ∃ h ∈ e.bodies.headers, h.name = key ∧ ∃ a,
      h.written[s.ordinal]? = some a ∧ sourced e.graph.program a s.parameter := by
  obtain ⟨r⟩ := (site_check_exact.mp ((check_tape_exact.mp ok).2.2.2.2 s mem)).1
  exact mode_evidence_recovers_original_formal_at_same_ordinal r

end Yulang.G21OriginalKind535
