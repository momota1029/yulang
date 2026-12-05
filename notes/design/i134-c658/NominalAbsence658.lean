import NominalBareGap658

open C658Bare
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C658Nominal

/-- Actual absence is distinct from lack of an authenticated owner.
Within the two supported declaration grammars, a companion either
is not authored or is authored under a different name. -/
inductive NominalAbsence where
  | bare (written : BareNominal)
  | otherCompanion (written : NominalDeclaration655)
  deriving DecidableEq, Repr

def NominalAbsenceWritten (e : ReadEntry) (n : NomLit) (req : String) : NominalAbsence → Prop
  | .bare b => BareNominalWritten e n req b
  | .otherCompanion d => NominalDeclarationWritten655 e n d ∧
      d.declaration.label ≠ req ∧ d.declaration.method ≠ req

def readNominalAbsence (e : ReadEntry) (n : NomLit) (req : String) : Option NominalAbsence :=
  match readBareNominal e n req with
  | some b => some (.bare b)
  | none => do
    let d ← readNominalDeclaration655 e n
    if d.declaration.label ≠ req ∧ d.declaration.method ≠ req then
      some (.otherCompanion d)
    else none

theorem bare_and_companion_disjoint658 {e : ReadEntry} {n : NomLit} {req : String}
    {b : BareNominal} {d : NominalDeclaration655}
    (bare : BareNominalWritten e n req b) (other : NominalDeclarationWritten655 e n d) : False := by
  have owners := bare.1.symm.trans other.1
  have same := (List.cons.inj owners).1
  have clean : '\n' ∉ d.owner.text.toList := same ▸ bare.2.2.1
  have whole : splitAll d.owner.text "\n" = [d.owner.text] :=
    splitAll_clean_token623 '\n' [] _ _ rfl clean
  have r : readCompanion d.owner.text = none := by
    simp only [readCompanion,splitFirst,whole,Option.bind_eq_bind,Option.bind_none]
  have present := other.2.1.1
  rw [r] at present
  contradiction

theorem nominal_absence_exact658 (e : ReadEntry) (n : NomLit) (req : String)
    (v : NominalAbsence) : readNominalAbsence e n req = some v ↔ NominalAbsenceWritten e n req v := by
  cases bd : readBareNominal e n req with
  | some b =>
    have bare := (bare_nominal_exact658 _ _ _ _).mp bd
    cases v with
    | bare w =>
      constructor
      · intro h
        have eq : b = w := by simpa only [readNominalAbsence,bd,Option.some.injEq,NominalAbsence.bare.injEq] using h
        exact eq ▸ bare
      · intro h
        have eq := Option.some.inj (bd.symm.trans ((bare_nominal_exact658 _ _ _ _).mpr h))
        subst w
        simp [readNominalAbsence,bd]
    | otherCompanion d =>
      have m : ¬ NominalAbsenceWritten e n req (.otherCompanion d) :=
        fun h => bare_and_companion_disjoint658 bare h.1
      simp [readNominalAbsence,bd,m]
  | none =>
    cases v with
    | bare b =>
      have m : ¬ NominalAbsenceWritten e n req (.bare b) := by
        intro h
        have contradiction' := (bare_nominal_exact658 _ _ _ _).mpr h
        rw [bd] at contradiction'
        contradiction
      refine ⟨?_,fun h => False.elim (m h)⟩
      intro accepted
      unfold readNominalAbsence at accepted
      rw [bd] at accepted
      obtain ⟨d,_,last⟩ := Option.bind_eq_some_iff.mp accepted
      split at last <;> cases last
    | otherCompanion d =>
      constructor
      · intro accepted
        unfold readNominalAbsence at accepted
        rw [bd] at accepted
        obtain ⟨d',r,last⟩ := Option.bind_eq_some_iff.mp accepted
        split at last
        · rename_i g
          cases Option.some.inj last
          exact ⟨(nominal_declaration_exact655 _ _ _).mp r,g.1,g.2⟩
        · contradiction
      · rintro ⟨w,fl,cm⟩
        simp [readNominalAbsence,bd,(nominal_declaration_exact655 _ _ _).mpr w,fl,cm]

/-- This certifies the bounded nominal upper absence only. It does not
select a role, infer any hidden payload, or establish a no-match. -/
theorem nominal_absence_has_no_upper_choice658 {e : ReadEntry} {t : UpperTerminal655}
    {n : NomLit} {v : NominalAbsence} (receiver : t.receiver = .nominal n)
    (absence : NominalAbsenceWritten e n t.parts.method v) :
    ∀ w, ¬ UpperChoiceWritten655 e t w := by
  cases v with
  | bare b => exact bare_nominal_has_no_existing_upper_choice658 receiver absence
  | otherCompanion d =>
    obtain ⟨unique,_,missing⟩ := absence
    intro w written
    simp only [UpperChoiceWritten655,receiver] at written
    obtain ⟨d',j,matchName,_⟩ := written
    have same := Option.some.inj (((nominal_declaration_exact655 _ _ _).mpr j).symm.trans
      ((nominal_declaration_exact655 _ _ _).mpr unique))
    subst d'
    exact missing matchName

#print axioms bare_and_companion_disjoint658
#print axioms nominal_absence_exact658
#print axioms nominal_absence_has_no_upper_choice658
end C658Nominal
