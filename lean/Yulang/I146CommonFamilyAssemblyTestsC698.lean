import Yulang.I146OrdinaryFamilyBridgeC698
import Yulang.I145EmitterControlsC697

/-! Three original family programs and the annotated callback now pass
through the same internal presentation operation. The comparison proofs
classify the outputs only, not the inputs to the operation. -/
namespace Yulang.I146.C698.Shared.Assembly

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I145.C697.Emitter (read)
open Yulang.I145.C697.Emitter.Controls
open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead)
open Yulang.I144
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C695 (Receipt)
open C695.FamilyHandoff (run start)
open Yulang.I146.C698.Shared

def Replays (i : SymbolicEntry.Input n) : Prop :=
  ∃ (r : Receipt (Program.family (s := 1) i)) (rd : Readback (Port n)),
    run i = .resumed r ∧ start i = .deferred r.before ∧
    presentation i.table i.ast = some rd ∧
    ∀ v out,
      (r.before.Holds v out ↔ ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out) ∧
      (r.plan.Up v out ↔ ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out)

theorem ordinary_family_replays (i : SymbolicEntry.Input n) (inside : F (Program.family (s := 1) i))
    (code : Yulang.I145.C697.Emitter.Receipt n) (got : read i = some code)
    (meaning : ∀ v out, Typed (Program.family (s := 1) i) v out ↔ code.Up v out)
    (ready : ∃ (z : RawRead n) (d : Draft n) (rd : Readback (Port n)),
      Yulang.I145.C697.Emitter.FiniteAdapter.run i.table i.ast = some z ∧
      simpleDraft z = some d ∧ checked d.allowed d.code = some rd) :
    Replays i := by
  obtain ⟨r,resume,_,_⟩ := C695.FamilyHandoff.fixed_family i inside
  obtain ⟨z,d,rd,zRan,dRan,rdRan⟩ := ready
  obtain ⟨present,first,models⟩ := real_family_replay_with_display
    i r resume code meaning got z zRan d dRan rd rdRan
  exact ⟨r,rd,resume,first,present,models⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem replay_send : Replays C690.Controls.send :=
  ordinary_family_replays _ (by decide +kernel) _ rfl send_receipt_model ⟨_,_,_,rfl,rfl,rfl⟩

theorem replay_captured_record : Replays C693.Structural.RecordGap.raw :=
  ordinary_family_replays _ C693.Structural.RecordGap.gap_inside.1 _ rfl record_receipt_model ⟨_,_,_,rfl,rfl,rfl⟩

theorem replay_escaping_poly : Replays C692.PolyControls.escapingInput :=
  ordinary_family_replays _ C692.PolyControls.escaping_in_F _ rfl escape_receipt_model ⟨_,_,_,rfl,rfl,rfl⟩

theorem replay_callback : Replays Yulang.I145.C697.Tail.Actual.input := by
  obtain ⟨r,rd,resume,first,present,results⟩ := auto_callback_actual_all_models
  refine ⟨r,rd,resume,first,present,fun v out => ?_⟩
  obtain ⟨rd',captured,known⟩ := auto_callback_checked
  have equal : rd' = rd := Option.some.inj (captured.symm.trans present)
  subst rd'
  have codeRead := (checked_contract [71] comparison rd known).2.2
  have centerNeutral : (∃ env : Port 1 → Computation, rd.Up 1 env out) ↔
      ∃ env : Port 1 → Computation, Centers v env ∧ rd.Up 1 env out := by
    constructor
    · rintro ⟨env,holds⟩
      let adjusted : Port 1 → Computation
        | .center c => (v c,Common.rowEmpty)
        | x => env x
      have yes := (codeRead _ env _).mp holds
      rw [comparison,saturated_code_eval] at yes
      refine ⟨adjusted,fun _ => rfl,(codeRead _ _ _).mpr ?_⟩
      rw [comparison,saturated_code_eval]
      exact yes
    · rintro ⟨env,_,hold⟩
      exact ⟨env,hold⟩
  exact ⟨(results v out).1.trans centerNeutral,(results v out).2.trans centerNeutral⟩

#guard (presentation C690.Controls.send.table C690.Controls.send.ast).isSome
#guard (presentation C693.Structural.RecordGap.raw.table C693.Structural.RecordGap.raw.ast).isSome
#guard (presentation C692.PolyControls.escapingInput.table C692.PolyControls.escapingInput.ast).isSome
#guard (presentation Yulang.I145.C697.Tail.Actual.input.table Yulang.I145.C697.Tail.Actual.input.ast).isSome

end Yulang.I146.C698.Shared.Assembly
