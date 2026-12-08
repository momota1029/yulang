import Yulang.I146CapturedRecordActualResidualC703
import Yulang.I146FamilySendActualResidualC701

/-! One provisional internal family reader. Width discharge is
chosen by ordinary computed ledger readiness, not a source-name
or source-shape test. All successful drafts use the same checked
public scheme operation. This is not a frozen inference entry. -/
namespace Yulang.I146.C703.FamilyReader

open Yulang.I141.C675 (Resolved)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify visibleName)
open Yulang.I146.C698.Shared (Readback checked)
open Yulang.I146.C698.Shared.Assembly (Port Draft Centers liftName selectedDraft portDraft)
open Yulang.I146.C702.Records (afterWidth)
open Yulang.I146.C702.Records.Policy (afterWidthDraft afterWidthReadback visitWith)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)

def widthDraft (table : Table n) (ast : Resolved s) : Option (Draft n) := do
  let (packet,cut) ← visitWith afterWidth table [] ast 0
  if packet.needs.isEmpty ∧ (codeSlots (packet.code.rename (classify cut))).all visibleName then
    some ⟨[],packet.code.rename (liftName ∘ classify cut)⟩
  else none

def draft (table : Table n) (ast : Resolved s) : Option (Draft n) :=
  (widthDraft table ast).orElse (fun _ => selectedDraft table ast)

def readback (table : Table n) (ast : Resolved s) : Option (Readback (Port n)) := do
  let d ← draft table ast
  checked d.allowed d.code

theorem the_width_policy_is_the_existing_structural_visit (table : Table n) (ast : Resolved 1) :
    widthDraft table ast = afterWidthDraft table ast := rfl

theorem actual_width_draft_is_not_replaced_by_a_fallback
    (table : Table n) (ast : Resolved s) (out : Draft n) (h : widthDraft table ast = some out) :
    readback table ast = checked out.allowed out.code := by
  simp only [readback,draft,h,Option.orElse,bind,Option.bind_some]

theorem width_failure_keeps_the_whole_old_presentation
    (table : Table n) (ast : Resolved s) (h : widthDraft table ast = none) :
    readback table ast = Yulang.I146.C698.Shared.Assembly.presentation table ast := by
  simp [readback,draft,h,Yulang.I146.C698.Shared.Assembly.presentation]

variable {n : Nat} {table : Table n}

theorem the_shared_family_reader_covers_all_captured_record_trees
    (fs : Capture.Spine table) (t : Tree) (known : Capture.OneCaptured fs) :
    ∃ r : Readback (Port n),
      readback table (Capture.program fs t) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨table,Capture.program fs t⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  obtain ⟨r,old,all⟩ := Capture.arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return fs t known
  have d := Capture.actual_nested_capture_yields_the_shared_draft fs t known
  have new := actual_width_draft_is_not_replaced_by_a_fallback table (Capture.program fs t) _
    ((the_width_policy_is_the_existing_structural_visit _ _).trans d)
  rw [afterWidthReadback,d] at old
  exact ⟨r,new.trans old,all⟩

end Yulang.I146.C703.FamilyReader
