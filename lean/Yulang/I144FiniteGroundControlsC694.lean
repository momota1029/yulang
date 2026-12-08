import Yulang.I144FiniteGroundPreviewC694

namespace Yulang.I144.C694.FinitePreview.Controls
open C690.Fragment (Program F)
open C690.Interface (Typed)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Typing)
open CommonEffectDeclarationInterpretation (interpret)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open C690.HandlerComposition (returns operation)

abbrev invariant := RepresentativeObstruction.input
abbrev invariantProgram := RepresentativeObstruction.program

def sampled (e : Resolved 1) : Input 1 :=
  ⟨[RepresentativeObstruction.authored],[],.handler .all 0
    (.request 0 RepresentativeObstruction.payload) (.var 0) e⟩

def combined := sampled Projected.Controls.recombine
def firstOnly := sampled Projected.Controls.first
def secondOnly := sampled Projected.Controls.second

theorem invariant_gives_exact_scheme (ok : supported invariant = true) :
    ∃ p, preview (n := 1) invariant = some p ∧
      ∀ v out, Typed invariantProgram v out ↔ p.Up v out :=
  actual_preview_principal invariant RepresentativeObstruction.inside ok

theorem combined_gives_exact_scheme (ok : supported combined = true) :
    ∃ p, preview (n := 1) combined = some p ∧
      ∀ v out, Typed (Program.ground (n := 1) combined) v out ↔ p.Up v out :=
  actual_preview_principal combined (by decide) ok

def unsplit : Declaration Empty :=
  ⟨1,81,[],.arrow RepresentativeObstruction.parameter .empty
    RepresentativeObstruction.parameter .empty,.base .unit⟩
def unsplitInput : Input 1 :=
  ⟨[unsplit],[],.handler .all 0 (.request 0 (.lam (.var 0))) (.var 0) (.var 0)⟩

theorem unsplit_typable :
    ∃ out, Typed (Program.ground (n := 1) unsplitInput) () out := by
  let d := interpret Empty.elim unsplit
  let S := [d]
  let act := RepresentativeObstruction.action
  let R := RepresentativeObstruction.unit
  let C := (pure (.base .bool) : Computation)
  have payload : Typing (scopes := 1) S [] (.lam (.var 0))
      (pure (Comp.arrow Common.model C C)) :=
    .lam (.var rfl (.mono (comp_refl _))) (comp_refl _)
  have action : Typing (scopes := 1) S [] (.request 0 (.lam (.var 0))) act :=
    .request (signature := d) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl payload (Common.subtype_refl _) (Common.rowLe_refl _)
  have ret : Typing (scopes := 1) S (returns [] act) (.var 0) R :=
    .var rfl (.mono (comp_refl _))
  let arm (l : Fin d.locals → Common.Ty) : Computation := pure (d.input l)
  refine ⟨(.top,Common.rowJoin (CommonSignedRows.commonResidual [d.key] act.2)
    (Common.rowJoin Common.rowEmpty Common.rowEmpty)),?_⟩
  exact .handler (signature := d) (operated := arm) rfl rfl action ret
    (fun _ => .var rfl (.mono (comp_refl _)))
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

end Yulang.I144.C694.FinitePreview.Controls
