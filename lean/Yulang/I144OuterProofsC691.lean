import Yulang.I144ValidateC691

namespace Yulang.I144.C691
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open Core.PresenceGeneration (Comp extend)
open Yulang.I142.C677 (Input Declarative raw)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open C690.FiniteApplication (valuation)
open BaseUnionCode (Mask)

theorem outcome_rejection {i : Program s n} (o : Outcome i) (h : o.isRejected = true) :
    ∀ v out, ¬ Typed i v out := by
  cases o with
  | rejected no => exact no
  | _ => try contradiction

theorem fixed_rejection : FixedRejectionC691 :=
  fun _ _ i _ h => outcome_rejection (run i) h

theorem indexed_up_sound (i : Program s n) (a : Scheme i) (v : Valuation i)
    (out : Computation) (h : a.Up v out) : Typed i v out := by
  obtain ⟨p,le⟩ := h
  have source := a.sound v p
  cases i with
  | ground i => exact Yulang.I143.C687.Subsumption.declarative i _ out source le
  | family i => exact Yulang.I143.C687.Subsumption.typing source le

theorem off_F (i : Program s n) (no : test i = false) : run i = original i := by
  simp [run,no]

theorem pending_exact {i : Program s n} (p : Pending i) (v : Valuation i) (out : Computation) :
    p.original.Holds v out ↔ Typed i v out := C690.Rejection.deferred_models _ _ _

theorem fromLegacy_image {i : Program s n} (o : C690.Interface.Outcome i)
    (v : Valuation i) (out : Computation) :
    (∃ a ∈ (ofLegacy o).results, a.Up v out) ↔
      ∃ a ∈ o.results, a.Up v out := by
  cases o with
  | returned xs =>
    change (∃ a ∈ xs.map lift, a.Up v out) ↔ _
    constructor
    · rintro ⟨a,mem,sub⟩
      obtain ⟨old,found,rfl⟩ := List.mem_map.mp mem
      exact ⟨old,found,sub⟩
    · rintro ⟨a,mem,sub⟩
      exact ⟨lift a,List.mem_map.mpr ⟨a,mem,rfl⟩,sub⟩
  | _ => simp [ofLegacy,Outcome.results,C690.Interface.Outcome.results]

theorem fromClosed_indexed (i : Input s) (f : C690.GroundClosure.Fm s)
    (models : ∀ c : Computation, f.Holds (extend Empty.elim c) ↔ Declarative i c)
    (p : C690.GroundClosure.Closed f) (out : Computation) :
    Declarative i out ↔ ∃ a ∈ (ofLegacy (C690.EntryPoint.fromClosed (n := n) i f models p)).results, a.Up () out :=
  (C690.LocalExactness.exact_closed_ground i f models p out).trans (fromLegacy_image (C690.EntryPoint.fromClosed (n := n) i f models p) () out).symm

theorem familyModel_exact (i : SymbolicEntry.Input n) (p : C690.ResidualComposition.Packet i.table i.ast)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (familyModel (s := s) i p).Up v out :=
  (p.exact v out).trans ⟨fun ⟨h,le⟩ => ⟨⟨(),h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.property,le⟩⟩

theorem family_actual (i : SymbolicEntry.Input n) (yes : F (Program.family (s := s) i))
    (p : C690.ResidualComposition.Packet i.table i.ast)
    (h : C690.ResidualComposition.compile i.table i.ast = some p) :
    run (Program.family (s := s) i) = .symbolic i p := by
  change test (Program.family (s := s) i) = true at yes
  simp [run,yes,resumeFamily,h]

theorem actual_family_principal (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (supported : C690.ResidualCoverage.Supported i.table i.ast) :
    ∃ a ∈ (run (Program.family (s := s) i)).results,
      ∀ v out, Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  obtain ⟨p,h⟩ := C690.ResidualCoverage.covers i.table i.ast supported
  rw [family_actual i inside p h]
  exact ⟨familyModel i p,List.mem_cons_self,familyModel_exact i p⟩

theorem actual_family_exact (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (supported : C690.ResidualCoverage.Supported i.table i.ast) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (run (Program.family (s := s) i)).results, a.Up v out := by
  obtain ⟨a,mem,exactModel⟩ := actual_family_principal i inside supported
  exact ⟨fun t => ⟨a,mem,(exactModel v out).mp t⟩,
    fun ⟨candidate,_,h⟩ => indexed_up_sound _ candidate v out h⟩

theorem validation_checked (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (p : C690.ResidualComposition.Packet i.table i.ast) (ready : p.ir.holds (valuation v)) (out : Computation) :
    Typed (Program.family (s := s) i) (valuation v) out ↔
      Comp.le Common.model (p.ir.read (valuation v)) out :=
  (p.exact _ _).trans ⟨And.right,fun h => ⟨ready,h⟩⟩

theorem validation_fiber_only (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (result : Selection (s := s) i v) (h : result.label = "empty here") :
    ∀ out, ¬ Typed (Program.family (s := s) i) (valuation v) out := by
  cases result with
  | emptyHere proof => exact proof
  | _ => simp [Selection.label] at h

theorem validation_keeps_unknown (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (p : C690.ResidualComposition.Packet i.table i.ast)
    (unknown : C690.ResidualGate.test v p.ir = none) :
    validate i v (.symbolic (s := s) i p) = .modelPending p := by
  simp [validate,validatePacket,unknown]

end Yulang.I144.C691
