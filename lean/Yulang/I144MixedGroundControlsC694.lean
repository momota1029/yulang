import Yulang.I144MixedGroundFrontC694

namespace Yulang.I144.C694.Mixed.Controls
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C693.GroundSchema.Plus (supported)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)

abbrev raw := C693.GroundSchema.Plus.Controls.mutated
abbrev rawProgram := C693.GroundSchema.Plus.Controls.mutation

theorem raw_old_support_failed : C693.GroundSchema.Plus.supported raw = false := rfl

theorem raw_representative_record :
    (C693.GenericFamily.discoverPlus (table := C693.GroundSchema.schema raw.declarations)
      (C693.GroundSchema.declaration Yulang.I143.C687.EchoApply.declaration)
      (.pair (.var 0) (.app (.var 1) (.var 0)) : Resolved 1)).isNone := by
  decide

theorem raw_supported : Mixed.supported raw = true := by
  let decl := C693.GroundSchema.declaration Yulang.I143.C687.EchoApply.declaration
  let arm : Resolved 1 := .pair (.var 0) (.app (.var 1) (.var 0))
  let table := C693.GroundSchema.schema raw.declarations
  have oldNone : C693.GenericFamily.discoverPlus (table := table) decl arm = none := by
    cases eq : C693.GenericFamily.discoverPlus (table := table) decl arm with
    | none => rfl
    | some x =>
      have old := raw_representative_record
      change (C693.GenericFamily.discoverPlus (table := table) decl arm).isNone = true at old
      simp [eq] at old
  have keep : C693.RelayScope.allows mask 0 arm = true := rfl
  have cov : decl.arg.tests (argFlags decl) true = true := rfl
  have fit : C693.GenericFamily.structurallyIncluded decl.arg decl.result = true := by
    change (C693.GenericFamily.checkUniform
      (.var (.inr (0 : Fin 1)) : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 1))
      (.var (.inr (0 : Fin 1)))).isSome = true
    simp [C693.GenericFamily.checkUniform]
  have nonempty : (discoverMixed (table := table) decl arm).isSome = true := by
    simp [discoverMixed,oldNone,keep,cov,fit]
  change ((((false || (discoverMixed (table := table) decl arm).isSome) && true) && true) && true) = true
  rw [nonempty]
  rfl

theorem raw_new_actual (cut credit : Nat) :
    ∃ p, run cut credit rawProgram = .guarded raw p :=
  actual_added cut credit raw C693.GroundSchema.Plus.Controls.mutated_is_in_F raw_supported
    raw_old_support_failed ⟨(),_,C693.GroundSchema.Plus.Controls.mutation_typed ()⟩

theorem raw_one_actual (cut credit : Nat) : (run cut credit rawProgram).plans.length = 1 := by
  obtain ⟨p,actual⟩ := raw_new_actual cut credit
  rw [actual]
  rfl

def nested (n k : Nat) : Resolved 1 :=
  match n with
  | 0 => .pair (.field 7 (.var k)) (.app (.var (k+1)) (.var k))
  | n+1 => .letE (.lit .unit) (nested n (k+1))

def widthAndRaw (n : Nat) : Input 1 := ⟨[C693.GroundSchema.Plus.UniformRelayControls.d],[],
  .handler .all 0 (.request 0 C693.GroundSchema.Plus.UniformRelayControls.payload)
    (.var 0) (nested n 0)⟩

abbrev Excluded := C693.GroundSchema.Plus.ExtremalControls.input 0

theorem excluded_still_unsupported : Mixed.supported Excluded = false := rfl

theorem excluded_stays_typed (cut credit : Nat) :
    (∃ out, Typed (Program.ground (n := 1) Excluded) () out) ∧
    run cut credit (Program.ground (n := 1) Excluded) =
      C693.GroundSchema.Plus.run (.ground Excluded) := by
  exact ⟨⟨_,C693.GroundSchema.Plus.ExtremalControls.well_typed 0 ()⟩,
    unsupported_unchanged cut credit Excluded excluded_still_unsupported⟩

end Yulang.I144.C694.Mixed.Controls
