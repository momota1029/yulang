import Yulang.I143EchoApply687

namespace Yulang.I143.C687.EchoControls
open EchoApply
open Common (Ty rowLe rowEmpty)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C685.ArrowShape (E)
open C679.LetEta (pure)
open Yulang.I142.C677 (Declarative)

theorem scalar_not_arrow (tag : Yulang.Inference.Base) (a b : Computation) :
    ¬ Common.Subtype (.base tag) (Comp.arrow Common.model a b) := by
  intro no
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have present : ProbeAt rowLe 0 e (Common.observeTy 0 (Comp.arrow Common.model a b)) (.arrowResult .trivial) :=
    trivial
  exact (producerLeAt_iff_probe _ _ _).mp (no 0 0) e _ present

theorem lit_not_app {Γ : List (Binding scopes)} {Γsig : List CommonEffectRecursiveSource.SemanticSignature}
    {x : CommonEffectRecursiveSource.Expr scopes} {out : Computation}
    (tag : Yulang.Inference.Base) : ¬ Typing Γsig Γ (.app (.lit tag) x) out := by
  intro h
  cases h with
  | app f x r =>
    cases f with
    | lit check => exact scalar_not_arrow _ _ _ check.1

theorem no_function (out : Computation) : ¬ Declarative missingFunction out := by
  intro h
  change Typing [sig] ([] : List (Binding 1)) (.handler .all 0 (.request 0 (.lit .bool))
    (.var 0) (.app (.lit .unit) (.var 0))) out at h
  obtain ⟨s,found,_,_,_,_,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
  obtain ⟨_,h,_,_⟩ := arms (fun _ => .top)
  exact lit_not_app _ h

theorem wrong_arg (out : Computation) : ¬ Declarative wrongArgument out := by
  intro h
  change Typing [sig] ([] : List (Binding 1)) (.handler .all 0 (.request 0 (.lit .bool))
    (.var 0) (.app (.var 1) (.lit .bool))) out at h
  obtain ⟨s,found,_,act,ret,ha,hr,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
  obtain rfl := (Option.some.inj found).symm
  obtain ⟨_,typed,_,_⟩ := arms (fun _ => .bottom)
  cases typed with
  | app f x r =>
    have hF := (C679.PurePairLet.mono_var (i := 1) rfl).mp f
    have bad := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hF.1
    cases x with
    | lit hi =>
      have contra := (MixedFamilyLimits.bottom_test bool).mp (Common.subtype_trans hi.1 bad.1)
      contradiction

theorem effect_present : effect (key,[0]) :=
  ⟨Directed.raw (n := 1) key,List.mem_cons_self,rfl⟩

theorem cannot_erase_continuation (V : Ty) : ¬ Declarative input (V,rowEmpty) :=
  fun t => (declarative_exact _).mp t |>.2 (key,[0]) effect_present

end Yulang.I143.C687.EchoControls
