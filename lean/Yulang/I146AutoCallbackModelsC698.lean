import Yulang.I146StructuralPortAssemblyC698

/-! Automatic readback of the real callback deferral: the assembler is
given only the declaration table and the resolved AST. The known shape of
its code appears in the proof below, never as an input to the assembler. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I145.C697.Tail.Actual (input selected)
open Yulang.I144
open C695 (Receipt)
open C695.FamilyHandoff (run start authentic_models)

def comparison : CompTerm (Name (Port 1)) :=
  saturatedCode [71] (.pure (.base .unit)) (.site 0) .tail .unit

theorem auto_callback_checked :
    ∃ rd : Readback (Port 1),
      presentation input.table input.ast = some rd ∧ checked [71] comparison = some rd :=
  ⟨_,rfl,rfl⟩

theorem port_quantifiers (keys : List Nat) (site : Nat) (b : Inference.Base)
    (rd : Readback (Port n))
    (known : checked keys (saturatedCode keys (.pure (.base .unit)) (.site site) .tail b) = some rd)
    (arity : Nat) (out : Computation) :
    (∃ val tail, Comp.le Common.model (saturated keys (.base .unit,Common.rowEmpty) val b tail) out) ↔
      ∃ env : Port n → Computation, rd.Up arity env out := by
  have checkedMeaning := (checked_contract keys _ rd known).2.2
  constructor
  · rintro ⟨val,tail,okay⟩
    let env : Port n → Computation
      | .tail => (.bottom,tail)
      | _ => (val,Common.rowEmpty)
    refine ⟨env,(checkedMeaning arity env _).mpr ?_⟩
    rw [saturated_code_eval]
    exact okay
  · rintro ⟨env,okay⟩
    have found := (checkedMeaning arity env _).mp okay
    rw [saturated_code_eval] at found
    exact ⟨(env (.site site)).1,(env .tail).2,found⟩

theorem auto_callback_actual_all_models :
    ∃ (r : Receipt selected) (rd : Readback (Port 1)),
      run input = .resumed r ∧ start input = .deferred r.before ∧
      presentation input.table input.ast = some rd ∧
      ∀ (v : Fin 1 → Common.Ty) (out : Computation),
        (r.before.Holds v out ↔ ∃ p, rd.Up 1 p out) ∧
        (r.plan.Up v out ↔ ∃ p, rd.Up 1 p out) := by
  obtain ⟨r,resumed,_,_,_⟩ := Yulang.I145.C697.Tail.Actual.actual_resumed_row_slice
  obtain ⟨rd,emitted,compare⟩ := auto_callback_checked
  have actual := authentic_models input r resumed
  refine ⟨r,rd,resumed,actual.1,emitted,fun v out => ?_⟩
  have right := (actual_callback_typed v out).trans (port_quantifiers [71] 0 .unit rd compare 1 out)
  have before := (C690.Rejection.deferred_models r.before v out).trans right
  exact ⟨before,(actual.2 v out).symm.trans before⟩

theorem denied_ast_keeps_no_public_result :
    presentation noPermission.table noPermission.ast = none := rfl

#guard (presentation input.table input.ast).isSome
#guard (presentation noPermission.table noPermission.ast).isNone

end Yulang.I146.C698.Shared.Assembly
