import Yulang.I146FamilyWidthCommonControlsC703

/-! One checked public reader over ground and symbolic source drafts.
The source representations still determine how to construct a draft.
A draft miss or a checker miss does not decide a type judgment. -/
namespace Yulang.I146.C703.ProgramReader

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation Residual Outcome)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared (Readback checked)
open Yulang.I146.C698.Shared.Assembly (Draft Port Centers)
open Yulang.I146.C700.Profile (sourceProfile dataFirst dataReadback)
open Yulang.I146.C700.Wide (extendedDraft scalarDraft)
open Yulang.I146.C700.Wide (structuralGate)
open Yulang.I146.C700.Conformance (GroundExact)
open Yulang.I146.C700.Certified (prepare)

def readDraft (d : Option (Draft n)) : Option (Readback (Port n)) :=
  d.bind fun x => checked x.allowed x.code

def checkedCandidates : List (Unit → Option (Draft n)) → Option (Readback (Port n))
  | [] => none
  | draft::more => (readDraft (draft ())).orElse (fun _ => checkedCandidates more)

def candidates : Program s n → List (Unit → Option (Draft n))
  | .ground x =>
    [fun _ => if sourceProfile x then scalarDraft structuralGate x else none,
      fun _ => extendedDraft (.ground x)]
  | .family x => [fun _ => FamilyReader.draft (s := 1) x.table x.ast]

def read (p : Program s n) : Option (Readback (Port n)) :=
  checkedCandidates (candidates p)

theorem no_extra_ground_case_is_enabled (i : Input s) :
    read (Program.ground (n := n) i) = dataFirst (.ground i) := by
  unfold read candidates dataFirst
  have last : checkedCandidates (n := n) [fun _ => extendedDraft (.ground i)] =
      Yulang.I146.C700.Wide.display (.ground i) := by
    change (readDraft (extendedDraft (.ground i))).orElse (fun _ => none) =
      readDraft (extendedDraft (.ground i))
    cases readDraft (extendedDraft (Program.ground (n := n) i)) <;> rfl
  have first : readDraft (n := n) (if sourceProfile i then scalarDraft structuralGate i else none) =
      dataReadback i := by
    cases flag : sourceProfile i <;> simp [dataReadback,readDraft,flag,bind]
  change (readDraft (if sourceProfile i then scalarDraft structuralGate i else none)).orElse
    (fun _ => checkedCandidates [fun _ => extendedDraft (.ground i)]) = _
  rw [first,last]

theorem there_is_one_checked_family_route (i : SymbolicEntry.Input n) :
    read (Program.family (s := s) i) = FamilyReader.readback (s := 1) i.table i.ast := by
  unfold read
  change (readDraft (FamilyReader.draft (s := 1) i.table i.ast)).orElse (fun _ => none) =
    readDraft (FamilyReader.draft (s := 1) i.table i.ast)
  cases readDraft (FamilyReader.draft (s := 1) i.table i.ast) <;> rfl

def Published : (p : Program s n) → Valuation p → Readback (Port n) → Computation → Prop
  | .ground _,_,r,out => ∃ ρ, r.Up s ρ out
  | .family _,v,r,out => ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out

def Exact (p : Program s n) : Prop :=
  ∃ r : Readback (Port n), read p = some r ∧ ∀ v out, Typed p v out ↔ Published p v r out

theorem ground_models_are_preserved (i : Input s) (old : GroundExact i) :
    Exact (Program.ground (n := 1) i) := by
  obtain ⟨r,found,proof⟩ := old
  exact ⟨r,(no_extra_ground_case_is_enabled i).trans found,fun _ out => proof out⟩

theorem family_models_are_preserved (i : SymbolicEntry.Input n) (new : FamilyReader.Exact i) :
    Exact (Program.family (s := 1) i) := by
  obtain ⟨r,found,proof⟩ := new
  exact ⟨r,(there_is_one_checked_family_route i).trans found,proof⟩

theorem compare_with_any_genuine_incoming_residual
    (p : Program s n) (ready : Exact p) (incoming : Outcome p) (old : Residual p)
    (isActual : incoming = .deferred old) :
    ∃ r : Readback (Port n), read p = some r ∧
      incoming = .deferred old ∧ ∀ v out, old.Holds v out ↔ Published p v r out := by
  obtain ⟨r,got,all⟩ := ready
  exact ⟨r,got,isActual,fun v out => (deferred_models old v out).trans (all v out)⟩

theorem compare_with_actual_prepared_packet (p : Program s n) (ready : Exact p) :
    ∃ r : Readback (Port n), read p = some r ∧
      ∀ v out, (Yulang.I144.C690.EntryPoint.original p).Holds v out ↔ Published p v r out := by
  obtain ⟨r,got,_,all⟩ := compare_with_any_genuine_incoming_residual p ready (prepare p) _ rfl
  exact ⟨r,got,all⟩

end Yulang.I146.C703.ProgramReader
