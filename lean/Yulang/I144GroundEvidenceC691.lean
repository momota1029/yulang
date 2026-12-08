import Yulang.I144DirectGroundC691

namespace Yulang.I144.C691.DirectGround
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C691.Boundary
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I141.C675 (eraseZeroUniversals)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679

def directTest (i : Input s) : Bool :=
  match normalise (eraseZeroUniversals (raw i)) with
  | none => false
  | some atoms => atoms.all CertifiedRigid.checked

theorem directTest_exact (i : Input s) :
    directTest i = true ↔ ∃ cs, RawPacket i cs ∧ cs.all CertifiedRigid.checked = true := by
  cases h : normalise (eraseZeroUniversals (raw i)) with
  | none => simp [directTest,h,RawPacket]
  | some cs =>
    simp only [directTest,h,RawPacket,Option.some.injEq]
    exact ⟨fun proof => ⟨cs,rfl,proof⟩,fun ⟨_,rfl,proof⟩ => proof⟩

theorem lexical_direct_checked : directTest (Lexical.emptyTable lexicalInput) = true := by rfl

theorem lexical_candidate_exact (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed lexical v out ↔
      ∃ a ∈ (Lexical.candidate lexical).results, a.Up v out := by
  have quiet : Lexical.quiet lexicalInput.ast = true := rfl
  have fits : F (Program.ground (n := 1) (Lexical.emptyTable lexicalInput)) :=
    Lexical.still_in_F (s := 1) lexicalInput quiet lexical_inside
  obtain ⟨cs,norm,check⟩ := (directTest_exact _).mp lexical_direct_checked
  change Typed (Program.family (s := 1) lexicalInput) v out ↔ ∃ a ∈
    (Lexical.candidate (Program.family (s := 1) lexicalInput)).results, a.Up v out
  rw [Lexical.pending_promotes lexicalInput lexical_inside quiet _ lexical_actual_pending]
  exact Lexical.inherited_exact lexicalInput quiet (direct_exact _ fits (Lexical.empty_admissible _) cs norm check) v out

end Yulang.I144.C691.DirectGround
