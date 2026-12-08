import Yulang.I146CenteredSchemeBridgeC700

/-! A retained root used as its own argument need not be rejected.
This finite, source-derived saturation treats only bare occurrences
and independent actual arguments. Its closure code preserves both the
root row and every result row. It is not enabled in the final runner. -/
namespace Yulang.I146.C700.SelfDemand

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (CallArrows conjunction_is_lower_for_all)
open Yulang.I146.C699.Local.Seed.Transport (CapturedInput FitsCapture clamp clamp_le_raw raw_le_clamp_of_calls
  clamp_fits_local narrow_captured_call)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le rows_mono)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

def Inputs := List (CapturedInput × Computation)

def authoredUses (x : Computation) (calls : Inputs) : List (Computation × Computation) :=
  calls.map fun c => (c.1.eval x,c.2)

def closeRoot (x : Computation) (calls : Inputs) : Computation :=
  clamp x (authoredUses x calls)

theorem smaller_root (x : Computation) (calls : Inputs) :
    Comp.le Common.model (closeRoot x calls) x := clamp_le_raw _ _

theorem admitted_root_moves_back (x : Computation) (calls : Inputs)
    (original : FitsCapture x.1 x calls) :
    Comp.le Common.model x (closeRoot x calls) := by
  apply raw_le_clamp_of_calls
  intro ty mem
  obtain ⟨app,seen,eq⟩ := List.mem_map.mp mem
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp seen
  exact eq ▸ original q m

theorem closed_root_fits_itself (raw : Computation) (calls : Inputs) :
    FitsCapture (closeRoot raw calls).1 (closeRoot raw calls) calls := by
  intro q mem
  have branch : Common.Subtype (closeRoot raw calls).1
      (Comp.arrow Common.model (q.1.eval raw) q.2) :=
    clamp_fits_local _ _ _ (List.mem_map.mpr ⟨(q.1.eval raw,q.2),List.mem_map.mpr ⟨q,mem,rfl⟩,rfl⟩)
  exact narrow_captured_call (q.1.narrow (smaller_root raw calls)) branch

theorem close_root_exact (calls : Inputs) (body : Computation → Computation)
    (honest : ∀ x y, Comp.le Common.model x y → Comp.le Common.model y x →
      Comp.le Common.model (body x) (body y)) (out : Computation) :
    (∃ x, FitsCapture x.1 x calls ∧
      Comp.le Common.model (fnValue x (body x) rowEmpty) out)
    ↔ (∃ raw, Comp.le Common.model (fnValue (closeRoot raw calls)
      (body (closeRoot raw calls)) rowEmpty) out) := by
  constructor
  · rintro ⟨x,checks,above⟩
    have forward := smaller_root x calls
    have reverse := admitted_root_moves_back x calls checks
    exact ⟨x,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨reverse,honest _ _ forward reverse,Common.rowLe_refl _⟩) above⟩
  · rintro ⟨raw,below⟩
    exact ⟨closeRoot raw calls,closed_root_fits_itself raw calls,below⟩

def retainedRootSelf : Input 1 := ⟨[],[],.lam (.app (.var 0) (.var 0))⟩

def selfCalls (result : Computation) : Inputs := [(.direct,result)]
def selfRow (a x : Computation) : Computation := evalRows x.2 a

theorem root_self_source_exact (out : Computation) :
    Declarative retainedRootSelf out ↔
      ∃ a raw, Comp.le Common.model
        (fnValue (closeRoot raw (selfCalls a)) (selfRow a (closeRoot raw (selfCalls a))) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (.var 0))) out ↔ _
  rw [Typing.lam_iff]
  have one (a : Computation) := close_root_exact (selfCalls a) (selfRow a)
    (fun x y h _ => rows_mono h.2 (comp_refl a)) out
  constructor
  · rintro ⟨x,b,has,up⟩
    obtain ⟨a,call,ret⟩ := (exact_call_shape
      (fun _ => mono_var (v := x) (i := 0) rfl)
      (fun _ => mono_var (v := x) (i := 0) rfl) b).mp has
    have f : FitsCapture x.1 x (selfCalls a) := by
      intro q mem
      obtain rfl := List.mem_singleton.mp mem
      exact call
    exact ⟨a,(one a).mp ⟨x,f,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨comp_refl _,ret,Common.rowLe_refl _⟩) up⟩⟩
  · rintro ⟨a,raw,h⟩
    obtain ⟨x,fit,up⟩ := (one a).mpr ⟨raw,h⟩
    exact ⟨x,selfRow a x,
      (exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl)
        (fun _ => mono_var (v := x) (i := 0) rfl) _).mpr
        ⟨a,fit (.direct,a) List.mem_cons_self,comp_refl _⟩,up⟩

theorem retained_self_is_a_typed_open_coverage_boundary :
    Yulang.I145.C696.Structural.CandidateF (Program.ground (n := 1) retainedRootSelf) ∧
      (∃ out, Declarative retainedRootSelf out) ∧
      Yulang.I146.C700.Profile.dataFirst (Program.ground (n := 1) retainedRootSelf) = none ∧
      Yulang.I146.C700.NoType.invalid retainedRootSelf.declarations retainedRootSelf.body = false := by
  let raw : Computation := (.bottom,rowEmpty)
  let a : Computation := (.base .unit,rowEmpty)
  let d := closeRoot raw (selfCalls a)
  exact ⟨by decide +kernel,⟨fnValue d (selfRow a d) rowEmpty,(root_self_source_exact _).mpr ⟨a,raw,comp_refl _⟩⟩,
    rfl,rfl⟩

end Yulang.I146.C700.SelfDemand
