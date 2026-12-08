import Yulang.I144GroundContrastC691
import Yulang.I144GeneralizedCaptureC691
import Yulang.I143StripCondition687

/-! Pure duplication is a semantic equality. A separately evaluated
effectful condition is not erased merely because both arms are identical. -/
namespace Yulang.I144.C691.EffectContrast
open C690.Fragment (Program F)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input External Declarative)
open Yulang.I143.C687
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

def flags : External := ⟨.base .bool,[45]⟩
def actions : External := ⟨.base .unit,[]⟩
def guardRow := (flags.eval 1).2
def action := actions.eval 1

def noGuard : Input 1 := ⟨[SharedStrip.declaration],[flags,actions],
  .handler .all 0 (.var 1) (.var 0) (.lit .bool)⟩
def guard : Input 1 := ⟨[SharedStrip.declaration],[flags,actions],
  .handler .all 0 (.branch (.var 0) (.var 1) (.var 1)) (.var 0) (.lit .bool)⟩

def low := SharedStrip.least action

theorem low_noguard : Declarative noGuard low :=
  (StripCondition.strip_minimum action low guardRow).mpr (comp_refl _)

theorem low_not_guard : ¬ Declarative guard low := by
  intro t
  have contains : guardRow (45,[0]) :=
    .inl ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩
  have required := StripCondition.unhandled_flag_survives action low guardRow (45,[0]) contains (by decide) t
  exact required.1

local instance (i : Input 1) : Decidable i.Admissible := C690.EntryPoint.admitted i

theorem noGuard_check : DirectGround.directTest noGuard = true := rfl
theorem guard_check : DirectGround.directTest guard = true := rfl

theorem actual_effect_contrast :
    (∃ p ∈ (run (C690.Controls.ground noGuard)).results, p.Up () low) ∧
    ¬ (∃ p ∈ (run (C690.Controls.ground guard)).results, p.Up () low) :=
  ⟨(GroundControls.certified_image noGuard (by decide) (by decide +kernel) noGuard_check low).mp low_noguard,
    fun h => low_not_guard ((GroundControls.certified_image guard (by decide) (by decide +kernel) guard_check low).mpr h)⟩

theorem raw_send_actual_principal :
    ∃ p ∈ (run C690.Controls.family).results, ∀ v out, Typed C690.Controls.family v out ↔ p.Up v out :=
  actual_family_principal C690.Controls.send (by decide) (.imported (r := ⟨71,0⟩) rfl rfl)

theorem old_union_example_original :
    (∃ out, Declarative C690.Controls.unionFixture out) ∧
      run (C690.Controls.ground C690.Controls.unionFixture) =
        original (C690.Controls.ground C690.Controls.unionFixture) :=
  ⟨⟨_,MinimalUnionCounterexample.typed⟩,GroundContrast.internal_union_kept⟩

end Yulang.I144.C691.EffectContrast
