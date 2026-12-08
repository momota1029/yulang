import Yulang.I146CheckedClosureLedgerC698

/-! Kernel-checked boundaries between an internal display candidate and
a justified exterior return. The positive test prevents overclaiming
coverage even after the discarded ill-typed closure has been repaired. -/
namespace Yulang.I146.C698.Shared.Assembly

open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144
open C690.Controls (both echo strip strip2)
open C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I143.C679.LetEta (pure comp_refl)
open CommonEffectRecursiveSource (Typing)

def discarded (body : Resolved 1) : Input 1 :=
  ⟨[],[],.lam (.letE (.lam body) (.app (.var 1) (.lit .unit)))⟩

def discardedBad : Input 1 := discarded (.app (.lit .int) (.lit .unit))
def discardedGood : Input 1 := discarded (.lit .unit)

theorem original_closure_drop_was_unsound :
    (∃ rd, combinedDisplay (Program.ground (n := 1) discardedBad) = some rd) ∧
      ∀ out, ¬ Declarative discardedBad out := by
  refine ⟨⟨_,rfl⟩,?_⟩
  intro out
  exact Yulang.I143.C687.LiteralCallReject.sound _ rfl _ _

theorem audited_keeps_bad_closure_unselected :
    auditedDisplay (Program.ground (n := 1) discardedBad) = none := rfl

theorem audited_both_unchanged :
    auditedDisplay (Program.ground (n := 1) both) = combinedDisplay (Program.ground both) := rfl

theorem audited_both_models :
    ∃ (rd : Readback (Port 1)) (p : C691.Scheme (Program.ground (n := 1) both)),
      auditedDisplay (Program.ground (n := 1) both) = some rd ∧
      p ∈ (C691.run (Program.ground (n := 1) both)).results ∧
      ∀ out, (Declarative both out ↔ ∃ env, rd.Up 1 env out) ∧
        (p.Up () out ↔ ∃ env, rd.Up 1 env out) := by
  rw [audited_both_unchanged]
  exact checked_both_actual_models

theorem discarded_good_typed : ∃ out, Declarative discardedGood out := by
  let u : Computation := Yulang.I143.C679.LetEta.pure (.base .unit)
  let f : Computation := Yulang.I143.C679.LetEta.pure (Core.PresenceGeneration.Comp.arrow Common.model u u)
  let answer : Computation := Yulang.I143.C679.LetEta.pure (Core.PresenceGeneration.Comp.arrow Common.model f u)
  refine ⟨answer,?_⟩
  change Typing [] [] (.lam (.letE (.lam (.lit .unit)) (.app (.var 1) (.lit .unit)))) answer
  refine .lam (a := f) (b := u) ?_ (comp_refl _)
  refine .letValue (a := f.1) rfl (.lam (a := u) (.lit (comp_refl _)) (comp_refl _)) ?_
  refine .app (a := u) (b := u) (ef := Common.rowEmpty)
    (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) ?_
  exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩

theorem discarded_good_emits : ∃ rd, auditedDisplay (Program.ground (n := 1) discardedGood) = some rd := ⟨_,rfl⟩

def discardedOpenCall : Input 1 := discarded (.app (.var 0) (.lit .unit))

theorem unused_open_call_typed : ∃ out, Declarative discardedOpenCall out := by
  let u : Computation := Yulang.I143.C679.LetEta.pure (.base .unit)
  let f : Computation := Yulang.I143.C679.LetEta.pure (Core.PresenceGeneration.Comp.arrow Common.model u u)
  let answer : Computation := Yulang.I143.C679.LetEta.pure (Core.PresenceGeneration.Comp.arrow Common.model f u)
  refine ⟨answer,?_⟩
  change Typing [] [] (.lam (.letE (.lam (.app (.var 0) (.lit .unit)))
    (.app (.var 1) (.lit .unit)))) answer
  have appBound : Core.PresenceGeneration.Comp.le Common.model
      (u.1,Common.rowJoin Common.rowEmpty u.2) u :=
    ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  refine .lam (a := f) (b := u) ?_ (comp_refl _)
  refine .letValue (a := answer.1) rfl
    (.lam (a := f) (.app (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) appBound) (comp_refl _)) ?_
  exact .app (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) appBound

theorem broad_candidate_still_not_total :
    Yulang.I145.C696.Structural.CandidateF (Program.ground (n := 1) discardedOpenCall) ∧
    (∃ out, Declarative discardedOpenCall out) ∧
      auditedDisplay (Program.ground (n := 1) discardedOpenCall) = none :=
  ⟨by decide +kernel,unused_open_call_typed,rfl⟩

theorem audited_replays_families (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    auditedDisplay (Program.family (s := s) i) = presentation i.table i.ast := rfl

theorem audited_scalar_ground {i : Input s} {d : Draft n} (found : Ground.draft i = some d) :
    auditedDisplay (Program.ground (n := n) i) = programDisplay (Program.ground (n := n) i) := by
  simp [auditedDisplay,programDisplay,auditedDraft,programDraft,found]

#guard (auditedDisplay (Program.ground (n := 1) both)).isSome
#guard (auditedDisplay (Program.ground (n := 1) echo)).isSome
#guard (auditedDisplay (Program.ground (n := 1) strip)).isSome
#guard (auditedDisplay (Program.ground (n := 1) strip2)).isSome
#guard (auditedDisplay (Program.family (s := 1) C690.Controls.send)).isSome
#guard (auditedDisplay (Program.family (s := 1) C693.Structural.RecordGap.raw)).isSome
#guard (auditedDisplay (Program.family (s := 1) C692.PolyControls.escapingInput)).isSome
#guard (auditedDisplay (Program.family (s := 1) Yulang.I145.C697.Tail.Actual.input)).isSome

end Yulang.I146.C698.Shared.Assembly
