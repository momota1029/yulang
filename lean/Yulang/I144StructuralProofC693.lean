import Yulang.I144StructuralC693

namespace Yulang.I144.C693.Structural
open Yulang.I144.C692
open Yulang.I144.C692.SavedPreview
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation Admissible)
open C691 (Scheme)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689

theorem sound (i : Program s n) (v : Valuation i) (out : Computation)
    (available : ∃ a ∈ (candidate i).answers, a.Up v out) : Typed i v out :=
  let ⟨a,_,w⟩ := available
  C691.indexed_up_sound i a v out w

theorem safe : FixedRejection := by
  intro s n i _ no
  generalize he : candidate i = x at no
  cases x with
  | indexed => contradiction
  | prior old => exact SavedPreview.reject_sound i old no

theorem resume_returns_exact (i : SymbolicEntry.Input n)
    (p : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed)
    (entry : candidate (Program.family (s := s) i) = .indexed i p)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (candidate (Program.family (s := s) i)).answers, a.Up v out := by
  rw [entry]
  change _ ↔ ∃ a ∈ [makeScheme (s := s) i p], a.Up v out
  simpa only [List.mem_singleton,exists_eq_left] using scheme_exact (s := s) i p v out

theorem resume_returns_principal (i : SymbolicEntry.Input n)
    (p : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed)
    (entry : candidate (Program.family (s := s) i) = .indexed i p) :
    ∃ a ∈ (candidate (Program.family (s := s) i)).answers, ∀ v out,
      Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [entry]
  exact ⟨_,List.mem_singleton_self _,scheme_exact i p⟩

theorem absent_keeps_real_residual (i : SymbolicEntry.Input n) (p : FamilyResidual.Packet i)
    (noneFound : compileVariant ([] : List (RuntimeSlot i.table Unit)) i.ast = none) :
    resume (s := s) i (.old (.inherited (.residual i p))) = .prior (.old (.inherited (.residual i p))) := by
  change (match compileVariant ([] : List (RuntimeSlot i.table Unit)) i.ast with
    | some p' => View.indexed (s := s) i p'
    | none => View.prior (.old (.inherited (.residual i p)))) = _
  rw [noneFound]

def examplePlan : TermPacket C692.PolyControls.tbl
    ([] : List (RuntimeSlot C692.PolyControls.tbl Unit)) Remaining.raw.ast.embed :=
  (compileVariant [] Remaining.raw.ast).get (by rfl)

theorem actual_variant_indexed :
    candidate Remaining.program = .indexed Remaining.raw examplePlan := by
  change resume Remaining.raw (SavedPreview.candidate Remaining.program) = _
  rw [Remaining.actual_unmodified_residual]
  rfl

theorem variant_indexed_principal :
    ∃ a ∈ (candidate Remaining.program).answers, ∀ v out, Typed Remaining.program v out ↔ a.Up v out :=
  resume_returns_principal Remaining.raw examplePlan actual_variant_indexed

theorem actual_variant_inhabited (v : Valuation Remaining.program) :
    ∃ a ∈ (candidate Remaining.program).answers, ∃ out, a.Up v out := by
  obtain ⟨out,h⟩ := Remaining.typed_at_all_centers v
  obtain ⟨a,mem,model⟩ := (resume_returns_exact Remaining.raw examplePlan actual_variant_indexed v out).mp h
  exact ⟨a,mem,out,model⟩

end Yulang.I144.C693.Structural
