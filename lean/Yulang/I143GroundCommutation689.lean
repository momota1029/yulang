import Yulang.I143SymbolicTyping689

/-! Instantiation of an already returned symbolic alternative agrees
with the resolved-source projection into the legacy actual solver. The
projection also accepts separately named centers when a supplied base
valuation happens to alias them; it never back-promotes that to a
parametric symbolic return. -/
namespace Yulang.I143.C689.GroundCommutation
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Sites readSites)
open FiniteGroundFamilies (groundInput specialise value)
open Yulang.Inference (Base)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def lower (i : Input n) (v : Fin n → Base) : Option (Yulang.I142.C677.Input 1) :=
  match readSites i.ast with
  | none => none
  | some a => match i.table[a.request]?, i.table[a.handler]? with
    | some x,some y => if specialise v x = specialise v y then some (groundInput v i.table x) else none
    | _,_ => none

theorem via_resolved_sites (i : Input n) (v : Fin n → Base) (a : Sites) (x y : SymbolicCenter.Ref n)
    (code : i.ast = SymbolicEntry.author a) (r : i.table[a.request]? = some x)
    (h : i.table[a.handler]? = some y) :
      lower i v = some (groundInput v i.table x) ↔
        SymbolicCenter.GroundMatch (value v) x y := by
  have same : specialise v x = specialise v y ↔ SymbolicCenter.GroundMatch (value v) x y := by
    constructor
    · intro eq
      exact (FiniteGroundFamilies.code_faithful v x y).mp (congrArg FiniteGroundFamilies.Class.key eq)
    · intro eq
      exact FiniteGroundFamilies.code_injective _ _ ((FiniteGroundFamilies.code_faithful v x y).mpr eq)
  simpa [lower,code,SymbolicEntry.read_written,r,h] using same

theorem from_return (i : Input n) (a : SymbolicEntry.Alternative n) (ret : SymbolicEntry.infer i = .symbolic a)
    (v : Fin n → Base) : lower i v = some (groundInput v i.table a.active) := by
  obtain ⟨code,_,r,h⟩ := (SymbolicEntry.returned_exact i a).mp ret
  simp [lower,code,SymbolicEntry.read_written,r,h]

def reencode (a : SymbolicEntry.Alternative n) (v : Fin n → Base) : Computation :=
  FixedSend.minimum (specialise v a.active).key (value v a.active.center)

theorem original_reference_preserved (i : Input n) (a : SymbolicEntry.Alternative n)
    (ret : SymbolicEntry.infer i = .symbolic a) :
    a.active ∈ i.table ∧ a.original = i.ast := by
  obtain ⟨_,original,r,_⟩ := (SymbolicEntry.returned_exact i a).mp ret
  exact ⟨List.mem_of_getElem? r,original⟩

theorem grounded_model_exact (i : Input n) (a : SymbolicEntry.Alternative n)
    (ret : SymbolicEntry.infer i = .symbolic a) (v : Fin n → Base)
    (g : Yulang.I142.C677.Input 1) (found : lower i v = some g) (out : Computation) :
    Yulang.I142.C677.Declarative g out ↔ Comp.le Common.model (reencode a v) out := by
  have same := Option.some.inj (found.symm.trans (from_return i a ret v))
  rw [same]
  exact IndexedGroundSend.closed_input_exact v i.table a.active
    (original_reference_preserved i a ret).1 out

theorem grounded_readback (i : Input n) (a : SymbolicEntry.Alternative n)
    (ret : SymbolicEntry.infer i = .symbolic a) (v : Fin n → Base)
    (g : Yulang.I142.C677.Input 1) (found : lower i v = some g) (keys : List Nat)
    (good : GroundProfile.check keys = true) (known : a.active.declaration ∈ keys) :
    PipelineImage.Image (Yulang.I142.C677.infer g) (reencode a v) := by
  have same := Option.some.inj (found.symm.trans (from_return i a ret v))
  subst g
  have hit := (original_reference_preserved i a ret).1
  have gate := GroundTableInvariance.direct_gate_same v i.table a.active hit
  have checked := GroundProfile.member_checked keys good a.active.declaration known (v a.active.center)
  exact IndexedGroundSend.actual_alternative v i.table a.active hit (gate.trans checked)

theorem grounded_principal (i : Input n) (a : SymbolicEntry.Alternative n)
    (ret : SymbolicEntry.infer i = .symbolic a) (v : Fin n → Base)
    (g : Yulang.I142.C677.Input 1) (found : lower i v = some g) (keys : List Nat)
    (good : GroundProfile.check keys = true) (known : a.active.declaration ∈ keys) :
    ∃ w ∈ (Yulang.I142.C677.infer g).alternatives, ∃ (rr : w.RParameters) (vv : w.VParameters),
       ∀ out, Yulang.I142.C677.Declarative g out ↔ Comp.le Common.model (w.instantiate rr vv) out := by
  obtain ⟨w,mem,rr,vv,eq⟩ := grounded_readback i a ret v g found keys good known
  refine ⟨w,mem,rr,vv,fun out => (grounded_model_exact i a ret v g found out).trans ?_⟩
  exact ⟨fun h => Subsumption.comp_trans ⟨eq.1.1,eq.2.1⟩ h,
    fun h => Subsumption.comp_trans ⟨eq.1.2,eq.2.2⟩ h⟩

end Yulang.I143.C689.GroundCommutation
