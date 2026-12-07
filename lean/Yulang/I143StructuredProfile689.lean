import Yulang.I143StructuredTable689

/-! Checked structured ground instantiation of an actual symbolic
return. The projection consumes the inferred reference of the unchanged
source, and the closed output is returned by the old strict solver. -/
namespace Yulang.I143.C689.StructuredProfile
open Yulang.I143.C687
open Yulang.I143.C688
open StructuredKeys (Shape Class specialise)
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.Inference (Base)

def shapes : List Shape :=
  GroundProfile.bases.map .atom ++
  GroundProfile.bases.flatMap (fun a => GroundProfile.bases.map (.pair a)) ++
  GroundProfile.bases.flatMap (fun a => GroundProfile.bases.map (.arrow a))

theorem complete_menu (u : Shape) : u ∈ shapes := by
  cases u with
  | atom a =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,GroundProfile.all_bases a,rfl⟩))
  | pair a b =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,GroundProfile.all_bases a,List.mem_map.mpr ⟨b,GroundProfile.all_bases b,rfl⟩⟩))
  | arrow a b =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,GroundProfile.all_bases a,List.mem_map.mpr ⟨b,GroundProfile.all_bases b,rfl⟩⟩)

def accepts (k : Nat) : Bool :=
  shapes.all fun a => DirectReceipt.checked (FixedSend.input (Class.key ⟨k,a⟩) a.term)
def check (keys : List Nat) : Bool := keys.all accepts

theorem member_checked (keys : List Nat) (ready : check keys = true) (k : Nat) (h : k ∈ keys) (a : Shape) :
    DirectReceipt.checked (FixedSend.input (Class.key ⟨k,a⟩) a.term) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp ready k h) a (complete_menu a)

def project (i : SymbolicEntry.Input n) (v : Fin n → Shape) : Option (Input 1) :=
  match OuterSymbolic.infer (s := 1) (.family i) with
  | .symbolic a => some (StructuredTable.input v i.table a.evidence.active)
  | _ => none

theorem uses_returned_reference (i : SymbolicEntry.Input n) (a : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := 1) (.family i) = .symbolic a) (v : Fin n → Shape) :
    project i v = some (StructuredTable.input v i.table a.evidence.active) := by
  simp only [project,ret]

theorem actual_has_principal_at_gate (i : SymbolicEntry.Input n) (a : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := 1) (.family i) = .symbolic a) (v : Fin n → Shape)
    (g : Input 1) (found : project i v = some g)
    (checked : DirectReceipt.checked (StructuredTable.singleton v a.evidence.active) = true) :
    ∃ z ∈ (infer g).alternatives, ∃ (rr : z.RParameters) (vv : z.VParameters),
      ∀ out, Declarative g out ↔ Comp.le Common.model (z.instantiate rr vv) out := by
  have eq := Option.some.inj (found.symm.trans (uses_returned_reference i a ret v))
  subst g
  have base := ((OuterSymbolic.return_exact i a).mp ret).1
  have mem := (GroundCommutation.original_reference_preserved i a.evidence base).1
  have gate := StructuredTable.receipt_same v i.table a.evidence.active mem
  have exact_model := StructuredTable.model_exact v i.table a.evidence.active mem
  obtain ⟨z,got,rr,vv,model⟩ := DirectReceipt.readback _ (StructuredTable.admissible _ _ _) (gate.trans checked) _
    ((exact_model _).mpr (C679.LetEta.comp_refl _))
  refine ⟨z,got,rr,vv,fun out => (exact_model out).trans ?_⟩
  exact ⟨fun step => Subsumption.comp_trans ⟨model.1.1,model.2.1⟩ step,
    fun step => Subsumption.comp_trans ⟨model.1.2,model.2.2⟩ step⟩

theorem actual_has_principal (i : SymbolicEntry.Input n) (a : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := 1) (.family i) = .symbolic a) (v : Fin n → Shape)
    (g : Input 1) (found : project i v = some g) (keys : List Nat) (ready : check keys = true)
    (h : a.evidence.active.declaration ∈ keys) :
    ∃ z ∈ (infer g).alternatives, ∃ (rr : z.RParameters) (vv : z.VParameters),
      ∀ out, Declarative g out ↔ Comp.le Common.model (z.instantiate rr vv) out :=
  actual_has_principal_at_gate i a ret v g found (member_checked keys ready _ h (v a.evidence.active.center))

end Yulang.I143.C689.StructuredProfile
