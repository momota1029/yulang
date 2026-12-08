import Yulang.I145ExistingCodeNormalC696
import Yulang.I145InternalReceiptC696

namespace Yulang.I145.C696.Readback
open Yulang.I144
open C690.Fragment (Program F)
open C690.Interface (Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp CompTerm)
open Yulang.I143.C689

def CodeUp (i : Program s n) (Param : Type) (code : CompTerm α)
    (decode : Valuation i → Param → α → Computation) (v : Valuation i)
    (out : Computation) : Prop :=
  ∃ p : Param, Comp.le Common.model (code.eval Common.model (decode v p)) out

/-- Compare a finite ordinary syntax code against an actual internal
resumption and against the original residual. This theorem does not
supply a runtime encoder: that program cannot be replaced by a
user-provided suggested scheme or by a semantic typing predicate. -/
theorem actual_internal_matches_code (i : SymbolicEntry.Input n) (Param : Type) (code : CompTerm α)
    (decode : Valuation (Program.family (s := s) i) → Param → α → Computation)
    (inside : F (Program.family (s := s) i))
    (meaning : ∀ v out, Typed (Program.family (s := s) i) v out ↔
      CodeUp (Program.family (s := s) i) Param code decode v out) :
    ∃ receipt : C695.Receipt (Program.family (s := s) i),
      C695.FamilyHandoff.start i = .deferred receipt.before ∧
      C695.FamilyHandoff.Joined (Program.family i) = .resumed receipt ∧
      ∀ v out, (receipt.before.Holds v out ↔ CodeUp (Program.family i) Param code decode v out) ∧
        (receipt.plan.Up v out ↔ CodeUp (Program.family i) Param code decode v out) := by
  obtain ⟨r,ran,before,models⟩ := C695.FamilyHandoff.fixed_family i inside
  refine ⟨r,before,ran,fun v out => ⟨?_,?_⟩⟩
  · exact (C690.Rejection.deferred_models r.before v out).trans (meaning v out)
  · exact (models v out).symm.trans (meaning v out)

theorem captured_record_actual_packet_comparison :
    ∃ r : C695.Receipt C693.Structural.RecordGap.program,
      C695.FamilyHandoff.start C693.Structural.RecordGap.raw = .deferred r.before ∧
      C695.FamilyHandoff.Joined C693.Structural.RecordGap.program = .resumed r ∧
      ∀ v out,
        r.plan.Up v out ↔ Comp.le Common.model
          ((cleanCode RecordGap.witnessCode).eval Common.model (RecordGap.slots v)) out := by
  have inside : F C693.Structural.RecordGap.program := contained Controls.stipulated_family.2.2
  let values := fun (v : Fin 1 → Common.Ty) (_ : Unit) => RecordGap.slots v
  have meaning v out :
      Typed C693.Structural.RecordGap.program v out ↔
      CodeUp C693.Structural.RecordGap.program Unit (cleanCode RecordGap.witnessCode) values v out :=
    (captured_record_uses_normal_code v out).trans ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩
  obtain ⟨r,start,joined,models⟩ :=
    actual_internal_matches_code C693.Structural.RecordGap.raw Unit _ values inside meaning
  exact ⟨r,start,joined,fun v out => (models v out).2.trans
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩⟩

theorem escaped_identity_actual_packet_comparison :
    ∃ r : C695.Receipt C692.PolyControls.escaping,
      C695.FamilyHandoff.start C692.PolyControls.escapingInput = .deferred r.before ∧
      C695.FamilyHandoff.Joined C692.PolyControls.escaping = .resumed r ∧
      ∀ v out, r.plan.Up v out ↔ ∃ a,
        Comp.le Common.model ((cleanCode Escaping.witnessCode).eval Common.model (Escaping.slots v a)) out := by
  have inside : F C692.PolyControls.escaping := contained Controls.stipulated_family.2.1
  obtain ⟨r,start,joined,models⟩ :=
    actual_internal_matches_code C692.PolyControls.escapingInput Computation _ Escaping.slots
      inside escaped_identity_uses_normal_code
  exact ⟨r,start,joined,fun v out => (models v out).2⟩

end Yulang.I145.C696.Readback
