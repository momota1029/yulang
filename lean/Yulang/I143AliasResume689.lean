import Yulang.I143SymbolicResidual689

/-! A separate later phase consumes the actual pending outer response.
It uses a supplied base valuation only at this phase and returns the
real legacy outcome. A nonmatching obligation stays pending with its
original source; a settled symbolic alternative is not specialized. -/
namespace Yulang.I143.C689.AliasResume
open Yulang.I143.C687
open Yulang.I143.C688
open OuterSymbolic (Response)
open Yulang.Inference (Base)
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def resumed (i : SymbolicEntry.Input n) (v : Fin n → Base) : Response 1 n :=
  match GroundCommutation.lower i v with
  | some g => .closed (Yulang.I142.C677.infer g)
  | none => .pendingFamily i

def step (before : Response 1 n) (v : Fin n → Base) : Response 1 n :=
  match before with
  | .pendingFamily i => resumed i v
  | checked => checked

theorem lower_models (i : SymbolicEntry.Input n) (r : SymbolicResidual.Alias n)
    (found : SymbolicResidual.inspect i = some r) (v : Fin n → Base) :
    (∃ g, GroundCommutation.lower i v = some g) ↔ r.Holds (FiniteGroundFamilies.value v) := by
  obtain ⟨code,req,hd⟩ := (SymbolicResidual.inspect_exact i r).mp found
  have same := GroundCommutation.via_resolved_sites i v r.sites r.request r.handler code req hd
  constructor
  · rintro ⟨g,h⟩
    apply same.mp
    unfold GroundCommutation.lower at h ⊢
    simp only [code,SymbolicEntry.read_written,req,hd] at h ⊢
    split at h
    · rename_i eq
      simp [eq]
    · contradiction
  · intro ok
    exact ⟨_,same.mpr ok⟩

theorem residual_exact_models (i : SymbolicEntry.Input n) (r : SymbolicResidual.Alias n)
    (read : SymbolicResidual.inspect i = some r) (v : Fin n → Base) :
    (∃ g, GroundCommutation.lower i v = some g) ↔
    ∃ out, SymbolicTyping.TypingAt i (FiniteGroundFamilies.value v) out :=
  (lower_models i r read v).trans (SymbolicResidual.private_models i r read _)

theorem actual_after_pending (i : SymbolicEntry.Input n) (r : SymbolicResidual.Alias n)
    (before : OuterSymbolic.infer (s := 1) (.family i) = .pendingFamily i)
    (read : SymbolicResidual.inspect i = some r) (v : Fin n → Base)
    (ok : r.Holds (FiniteGroundFamilies.value v)) :
    step (OuterSymbolic.infer (.family i)) v =
      .closed (Yulang.I142.C677.infer (FiniteGroundFamilies.groundInput v i.table r.request)) := by
  rw [before]
  obtain ⟨code,req,hd⟩ := (SymbolicResidual.inspect_exact i r).mp read
  have h := (GroundCommutation.via_resolved_sites i v r.sites r.request r.handler code req hd).mpr ok
  simp only [step,resumed,h]

theorem failed_condition_preserves (i : SymbolicEntry.Input n) (r : SymbolicResidual.Alias n)
    (before : OuterSymbolic.infer (s := 1) (.family i) = .pendingFamily i)
    (read : SymbolicResidual.inspect i = some r) (v : Fin n → Base)
    (no : ¬ r.Holds (FiniteGroundFamilies.value v)) :
    step (OuterSymbolic.infer (.family i)) v = .pendingFamily i := by
  have impossible : ¬ ∃ g, GroundCommutation.lower i v = some g :=
    fun h => no ((lower_models i r read v).mp h)
  have missing : GroundCommutation.lower i v = none := by
    cases hit : GroundCommutation.lower i v with
    | none => rfl
    | some g => exact False.elim (impossible ⟨g,hit⟩)
  simp only [before,step,resumed,missing]

theorem resumed_reads_minimum (i : SymbolicEntry.Input n) (r : SymbolicResidual.Alias n)
    (read : SymbolicResidual.inspect i = some r) (v : Fin n → Base)
    (ok : r.Holds (FiniteGroundFamilies.value v)) (keys : List Nat)
    (checked : GroundProfile.check keys = true) (mem : r.request.declaration ∈ keys) :
    ∃ z, resumed i v = .closed z ∧
      PipelineImage.Image z (FixedSend.minimum (FiniteGroundFamilies.specialise v r.request).key
        (FiniteGroundFamilies.value v r.request.center)) := by
  obtain ⟨code,req,hd⟩ := (SymbolicResidual.inspect_exact i r).mp read
  have hit := (GroundCommutation.via_resolved_sites i v r.sites r.request r.handler code req hd).mpr ok
  have here : r.request ∈ i.table := List.mem_of_getElem? req
  have route := GroundTableInvariance.direct_gate_same v i.table r.request here
  have direct := GroundProfile.member_checked keys checked _ mem (v r.request.center)
  exact ⟨_,by simp only [resumed,hit],
    IndexedGroundSend.actual_alternative v i.table r.request here (route.trans direct)⟩

end Yulang.I143.C689.AliasResume
