import Yulang.I144EnvelopeArmC694

namespace Yulang.I144.C694.Envelope.Controls
open CommonEffectDeclarationInterpretation (interpret)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open C690.HandlerComposition (operation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C687

def echoArm : Resolved 1 := .app (.var 1) (.var 0)

theorem linked_concrete (S : List SemanticSignature) (Γ : List (Binding 1))
    (l : Fin EchoApply.declaration.locals → Common.Ty) (act : Computation) :
    Typing S (operation Γ (interpret Empty.elim EchoApply.declaration) l act) echoArm.embed act := by
  let r := C693.GroundSchema.declaration EchoApply.declaration
  exact ((C693.GenericFamily.relaySite r rfl Fin.elim0 l Γ act).models S act).mpr (comp_refl _)

theorem linked_abstract_impossible (S : List SemanticSignature) (Γ : List (Binding 1))
    (act out : Computation) :
    ¬ Typing S (abstractOperation Γ EchoApply.declaration act) echoArm.embed out := by
  intro h
  let A := abstractOperation Γ EchoApply.declaration act
  obtain ⟨dom,range,eff,k,x,_⟩ := (Typing.app_iff S A (.var 1) (.var 0) out).mp h
  have kn := ((Yulang.I143.C679.PurePairLet.mono_var (sig := S) (Γ := A) (i := 1)
    (v := pure (Comp.arrow Common.model (pure .bottom) act)) rfl).mp k).1
  have found := ((Yulang.I143.C679.PurePairLet.mono_var (sig := S) (Γ := A) (i := 0)
    (v := pure .top) rfl).mp x).1
  have tooSmall := ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp kn).1
  exact RepresentativeObstruction.top_not_bottom (Common.subtype_trans found tooSmall)

theorem invariant_abstract_positive (S : List SemanticSignature) (Γ : List (Binding 1))
    (action : Computation) :
    Typing S (abstractOperation Γ RepresentativeObstruction.authored action)
      RepresentativeObstruction.body.embed (pure (abstractPayload RepresentativeObstruction.authored)) :=
  .var rfl (.mono (comp_refl _))

theorem invariant_positive_at_all (S : List SemanticSignature) (Γ : List (Binding 1))
    (action : Computation) (l : Fin RepresentativeObstruction.authored.locals → Common.Ty) :
    Typing S (operation Γ (interpret Empty.elim RepresentativeObstruction.authored) l action)
      RepresentativeObstruction.body.embed (pure (abstractPayload RepresentativeObstruction.authored)) :=
  all_local_typings S Γ RepresentativeObstruction.authored action RepresentativeObstruction.body _
    (invariant_abstract_positive S Γ action) l

theorem no_concrete_dominates_envelope (x : Common.Ty) :
    ¬ Common.Subtype (abstractPayload RepresentativeObstruction.authored)
      (RepresentativeObstruction.encode x) := by
  intro le
  let u : Common.Ty := .base .unit
  let lowerArrow : Common.Ty := Common.arrow .bottom Common.rowEmpty u Common.rowEmpty
  let chosenArrow : Common.Ty := Common.arrow x Common.rowEmpty u Common.rowEmpty
  have factors := (Common.common_pair_iff .top lowerArrow x chosenArrow).mp le
  have contrad := ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp factors.2).1
  exact RepresentativeObstruction.top_not_bottom (Common.subtype_trans factors.1 contrad)

end Yulang.I144.C694.Envelope.Controls
