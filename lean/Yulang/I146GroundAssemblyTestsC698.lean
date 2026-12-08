import Yulang.I146GroundAssemblyC698
import Yulang.I144GroundPrincipalC691

/-! Actual ground returns and the common structural display compared on
the independent source type, with no fixture code passed into the emitter. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144
open C690.Fragment (Program)
open C690.Controls (echo strip strip2)
open Yulang.I146.C698.Shared
open Yulang.I145.C697.GroundChecks (echo_public strip_public strip2_public)
open Yulang.I145.C697.Emitter (join_empty_left join_empty_right)

def GroundResult (i : Input s) (rd : Readback (Port 1)) : Prop :=
  programDisplay (Program.ground i) = some rd ∧
    ∀ (p : Port 1 → Computation) out, Declarative i out ↔ rd.Up s p out

theorem checked_ground_connection (i : Input s) (d : Draft 1) (r : Readback (Port 1))
    (found : Ground.draft i = some d) (check : checked d.allowed d.code = some r)
    (meaning : ∀ (env : Port 1 → Computation) out, Declarative i out ↔
      Comp.le Common.model (d.code.eval Common.model (Shared.decode s env)) out) :
    GroundResult i r := by
  refine ⟨?_,fun p out => (meaning p out).trans ((checked_contract _ _ _ check).2.2 s p out).symm⟩
  simp [programDisplay,programDraft,found,check]

def emittedEcho : Draft 1 :=
  ⟨[],⟨.base .bool,.join (.join .empty .empty) (.join (.var (.operation 31)) .empty)⟩⟩

def emittedStrip : Draft 1 :=
  ⟨[],⟨.union (.base .int) (.base .bool),.join .empty .empty⟩⟩

theorem echo_generated : ∃ rd, GroundResult echo rd := by
  refine ⟨_,checked_ground_connection echo emittedEcho _ rfl rfl ?_⟩
  intro env out
  refine (echo_public out).trans ?_
  change Comp.le Common.model (.base .bool,(CommonSignedRows.commonAlgebra 1).head 31) out ↔
    Comp.le Common.model (.base .bool,Common.rowJoin (Common.rowJoin Common.rowEmpty Common.rowEmpty)
      (Common.rowJoin ((CommonSignedRows.commonAlgebra 1).head 31) Common.rowEmpty)) out
  have q : Common.rowJoin ((CommonSignedRows.commonAlgebra 1).head 31) Common.rowEmpty = (CommonSignedRows.commonAlgebra 1).head 31 := join_empty_right _
  rw [join_empty_left,join_empty_left,q]

theorem strip_generated : ∃ rd, GroundResult strip rd := by
  refine ⟨_,checked_ground_connection strip emittedStrip _ rfl rfl ?_⟩
  intro env out
  refine (strip_public out).trans ?_
  change Comp.le Common.model (.union (.base .int) (.base .bool),Common.rowEmpty) out ↔
    Comp.le Common.model (.union (.base .int) (.base .bool),Common.rowJoin Common.rowEmpty Common.rowEmpty) out
  rw [join_empty_left]

theorem strip2_generated : ∃ rd, GroundResult strip2 rd := by
  refine ⟨_,checked_ground_connection strip2 emittedStrip _ rfl rfl ?_⟩
  intro env out
  refine (strip2_public out).trans ?_
  change Comp.le Common.model (.union (.base .int) (.base .bool),Common.rowEmpty) out ↔
    Comp.le Common.model (.union (.base .int) (.base .bool),Common.rowJoin Common.rowEmpty Common.rowEmpty) out
  rw [join_empty_left]

theorem echo_actual_ground_display :
    ∃ (r : Readback (Port 1)) (p : _), GroundResult echo r ∧
      p ∈ (Yulang.I143.C678.resume echo).alternatives ∧
      ∀ env out, Yulang.I145.C696.Readback.ExistingGroundUp p out ↔ r.Up 1 env out := by
  obtain ⟨rd,shown,exactly⟩ := echo_generated
  obtain ⟨p,mem,source⟩ := Yulang.I145.C696.Readback.echo_existing_principal
  exact ⟨rd,p,⟨shown,exactly⟩,mem,fun p out => (source out).symm.trans (exactly p out)⟩

theorem strip_actual_ground_display :
    ∃ (r : Readback (Port 1)) (p : _), GroundResult strip r ∧
      p ∈ (C691.run (Program.ground (n := 1) strip)).results ∧
      ∀ env out, p.Up () out ↔ r.Up 1 env out := by
  obtain ⟨rd,shown,exactly⟩ := strip_generated
  obtain ⟨p,mem,source⟩ := C691.GroundPrincipal.strip_each_principal
  exact ⟨rd,p,⟨shown,exactly⟩,mem,fun p out => (source out).symm.trans (exactly p out)⟩

theorem strip2_actual_ground_display :
    ∃ (r : Readback (Port 1)) (p : _), GroundResult strip2 r ∧
      p ∈ (C691.run (Program.ground (n := 1) strip2)).results ∧
      ∀ env out, p.Up () out ↔ r.Up 1 env out := by
  obtain ⟨rd,shown,exactly⟩ := strip2_generated
  obtain ⟨p,mem,source⟩ := C691.GroundPrincipal.strip2_each_principal
  exact ⟨rd,p,⟨shown,exactly⟩,mem,fun p out => (source out).symm.trans (exactly p out)⟩

theorem family_uses_common_display (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    programDisplay (Program.family (s := s) i) = presentation (s := 1) i.table i.ast := rfl

#guard (programDisplay (Program.ground (n := 1) echo)).isSome
#guard (programDisplay (Program.ground (n := 1) strip)).isSome
#guard (programDisplay (Program.ground (n := 1) strip2)).isSome
#guard (programDisplay (Program.ground (n := 1) C690.Controls.echoBad)).isNone
#guard (programDisplay (Program.family (s := 1) C690.Controls.send)).isSome
#guard (programDisplay (Program.family (s := 1) Yulang.I145.C697.Tail.Actual.input)).isSome

end Yulang.I146.C698.Shared.Assembly
