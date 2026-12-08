import Yulang.I144ArrowPolicyProbeC694

/-! A separate, guarded preview returns proof-carrying symbolic plans.
It does not reinterpret or overwrite the previous entry's status. -/
namespace Yulang.I144.C694.ArrowPilot
open C693.GenericFamily (Decl)
open C693.GroundSchema (Root schema env)
open C690.Fragment (Program F expr test)
open C690.Interface (Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)

def decideCover {table : List (Decl n)} (r : Decl n) (arm : Resolved s) :
    Option (FiniteCover.Cover table r arm) :=
  (FinitePreview.decideCover r arm).orElse fun _ => ArrowCover.discover r arm

def supported (i : Input s) : Bool :=
  FinitePolicy.supportedWith (schema i.declarations) decideCover i.body

def prepare (i : Input s) : Option (Root i) :=
  if test (Program.ground (n := 0) i) && supported i then
    FinitePolicy.compileWith decideCover (env s (schema i.declarations) i.context) i.body
  else none

def preview (i : Input s) : Option (C691.Scheme (Program.ground (n := n) i)) :=
  (prepare i).map (C693.GroundSchema.scheme i)

theorem ground_test_scope_insensitive (i : Input s) :
    test (Program.ground (n := n) i) = test (Program.ground (n := 0) i) := rfl

theorem prepare_covered (i : Input s) (inside : F (Program.ground (n := n) i))
    (ok : supported i = true) : ∃ p, prepare i = some p := by
  have shape : expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body = true :=
    (Bool.and_eq_true_iff.mp inside).2
  obtain ⟨p,found⟩ := FinitePolicy.coversWith decideCover i.body (env s (schema i.declarations) i.context)
    (i.context.map (fun _ => .ordinary)) false (by simp [env])
    (by rw [C693.GroundSchema.schema_length]; exact shape) ok
  change test (Program.ground (n := n) i) = true at inside
  rw [ground_test_scope_insensitive] at inside
  exact ⟨p,by simp [prepare,inside,ok,found]⟩

theorem actual_preview_principal (i : Input s) (inside : F (Program.ground (n := n) i))
    (ok : supported i = true) :
    ∃ a, preview (n := n) i = some a ∧ ∀ v out, Typed (Program.ground (n := n) i) v out ↔ a.Up v out := by
  obtain ⟨p,actual⟩ := prepare_covered i inside ok
  exact ⟨C693.GroundSchema.scheme i p,by simp [preview,actual],
    C693.GroundSchema.plan_exact i p⟩

theorem actual_preview_exact (i : Input s) (inside : F (Program.ground (n := n) i))
    (ok : supported i = true) (v : Valuation (Program.ground (n := n) i)) (out : Computation) :
    Typed (Program.ground (n := n) i) v out ↔
      ∃ a, preview (n := n) i = some a ∧ a.Up v out := by
  obtain ⟨a,actual,all⟩ := actual_preview_principal i inside ok
  rw [actual]
  constructor
  · intro h; exact ⟨a,rfl,(all v out).mp h⟩
  · rintro ⟨x,eq,models⟩
    obtain rfl := Option.some.inj eq
    exact (all v out).mpr models

theorem unsupported_no_shortcut (i : Input s) (no : supported i = false) :
    preview (n := n) i = none := by simp [preview,prepare,no]

theorem unsplit_supported : supported FinitePreview.Controls.unsplitInput = true := by
  decide +kernel

theorem unsplit_shape_accepted :
    F (Program.ground (n := 1) FinitePreview.Controls.unsplitInput) := by decide

theorem actual_arrow_scheme :
    ∃ p, preview (n := 1) FinitePreview.Controls.unsplitInput = some p ∧
      ∀ v out, Typed (Program.ground (n := 1) FinitePreview.Controls.unsplitInput) v out ↔ p.Up v out :=
  actual_preview_principal _ unsplit_shape_accepted unsplit_supported

end Yulang.I144.C694.ArrowPilot
