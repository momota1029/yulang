import Yulang.I145NoBareTailCoverC697
import Yulang.I145RefinedResidualGateC696

/-! An ordinary first-order boundary call under a handle, with no local
operation type variables. Its exact row slice pinpoints the effect-row
readback issue without refuting arbitrary value-type public encodings. -/
namespace Yulang.I145.C697.Tail.Actual

open Yulang.I144
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open CommonEffectRecursiveSource (Typing Binding Expr)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I145.C697.Arrow (fnValue arrow_le readApp fixed_function)
open Common CommonSignedRows
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I144.C690.HandlerComposition (joinArms arm_minima)

def input : SymbolicEntry.Input 1 :=
  ⟨[⟨71,0⟩],.lam (.handler .all 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))⟩

def selected := C690.Fragment.Program.family (s := 1) input
def unitCenter (_ : Fin 1) : Common.Ty := .base .unit

def table := [FixedSend.sig 71 (.base .unit)]
def action : Expr 1 := .app (.var 0) (.lit .unit)
def body : Expr 1 := .handler .all 0 action (.var 0) (.lit .unit)
def unitEff (row : Row) : Computation := (.base .unit,row)

def callback (row : Row) : Computation :=
  fnValue (unitEff rowEmpty) (unitEff row) rowEmpty

def target (arg out : Row) : Computation :=
  fnValue (callback arg) (unitEff out) rowEmpty

theorem body_call_min (r : Row) (out : Computation) :
    Typing table [.mono (callback r)] action out ↔ Comp.le Common.model (unitEff r) out := by
  have ordinary :
      Typing table [.mono (callback r)] action out ↔
        readApp (callback r) (unitEff rowEmpty) out := by
    unfold action
    rw [Typing.app_iff]
    constructor
    · rintro ⟨a,b,fx,callee,arg,after⟩
      have f := (mono_var (i := 0) (v := callback r) rfl).mp callee
      have arg' := (Typing.lit_iff table [.mono (callback r)] .unit a).mp arg
      exact ⟨a,b,fx,f,arg',after⟩
    · rintro ⟨a,b,fx,f,arg,after⟩
      exact ⟨a,b,fx,(mono_var (i := 0) (v := callback r) rfl).mpr f,
        (Typing.lit_iff table [.mono (callback r)] .unit a).mpr arg,after⟩
  have eq : Yulang.I145.C697.Arrow.evalRows rowEmpty (unitEff r) = unitEff r :=
    Prod.ext rfl (Yulang.I145.C697.Emitter.join_empty_left r)
  exact ordinary.trans ((fixed_function _ _ _ _ _).trans
    ⟨fun h => eq ▸ h.2,fun h => ⟨comp_refl _,eq.symm ▸ h⟩⟩)

theorem body_min (r : Row) (out : Computation) :
    Typing table [.mono (callback r)] body out ↔
      Comp.le Common.model (unitEff (commonResidual [71] r)) out := by
  have step := arm_minima table [.mono (callback r)] .all 0 (FixedSend.sig 71 (.base .unit))
    rfl rfl action (.var 0) (.lit .unit) (unitEff r) (unitEff rowEmpty) out
      (fun _ => unitEff rowEmpty) (body_call_min r)
      (fun _ => mono_var (i := 0) (v := unitEff rowEmpty) rfl)
      (fun _ x => Typing.lit_iff table _ .unit x)
  apply step.trans
  constructor
  · intro all
    have h := all (fun _ => .base .unit)
    exact ⟨(Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mp h.1 |>.1,
      fun p x => h.2 p (.inl x)⟩
  · intro h _
    exact ⟨(Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨h.1,h.1⟩,
      fun p y => y.elim (h.2 p) (fun z => z.elim False.elim False.elim)⟩

theorem actual_row_slice (r upper : Row) :
    C690.Interface.Typed selected unitCenter (target r upper) ↔
      rowLe (commonResidual [71] r) upper := by
  change Typing table [] (.lam body) (target r upper) ↔ _
  constructor
  · intro typed
    obtain ⟨a,b,inside,arr⟩ := (Typing.lam_iff table [] body _).mp typed
    change Comp.le Common.model (fnValue a b rowEmpty) (fnValue (callback r) (unitEff upper) rowEmpty) at arr
    obtain ⟨arg,res,_⟩ := (arrow_le _ _ _ _ _ _).mp arr
    have smaller := C690.CaptureTransport.typing_refines inside
      (C690.CaptureTransport.Env.cons (.mono arg) (.same []))
    exact (le_trans _ _ _ ((body_min r b).mp smaller) res).2
  · intro ok
    have branch := (body_min r (unitEff upper)).mpr ⟨Common.subtype_refl _,ok⟩
    exact .lam branch (comp_refl _)

theorem literal_source_inside : Yulang.I145.C696.Structural.CandidateF selected := by decide +kernel

theorem declaration_scope_valid : C690.Interface.Admissible selected := by
  intro a ha b hb _
  obtain rfl := List.mem_singleton.mp ha
  obtain rfl := List.mem_singleton.mp hb
  rfl

theorem preview_really_retains : Yulang.I145.C697.Emitter.read input = none := rfl

theorem actual_resumed_row_slice :
    ∃ r, C695.FamilyHandoff.run (s := 1) input = .resumed r ∧
      C695.FamilyHandoff.start input = .deferred r.before ∧
      Yulang.I145.C697.Emitter.readActual input = .retained (.resumed r) ∧
      ∀ a b, (r.before.Holds unitCenter (target a b) ↔ rowLe (commonResidual [71] a) b) ∧
        (r.plan.Up unitCenter (target a b) ↔ rowLe (commonResidual [71] a) b) := by
  obtain ⟨r,resumed,first,exactHow⟩ := C695.FamilyHandoff.fixed_family (s := 1) input
    (Yulang.I145.C696.Structural.candidate_inside_original literal_source_inside)
  exact ⟨r,resumed,first,Yulang.I145.C697.Emitter.retained_resume input r resumed preview_really_retains,
    fun a b => ⟨(C690.Rejection.deferred_models r.before unitCenter _).trans (actual_row_slice a b),
      (exactHow unitCenter _).symm.trans (actual_row_slice a b)⟩⟩

theorem extra_rank_is_an_actual_typed_result (n : Nat) :
    C690.Interface.Typed selected unitCenter (target (singleton (extraRank n 71)) rowEmpty) :=
  (actual_row_slice _ _).mpr (extraRank_removed n 71)

end Yulang.I145.C697.Tail.Actual
