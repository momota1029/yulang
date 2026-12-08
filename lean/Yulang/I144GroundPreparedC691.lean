import Yulang.I144CapturedProofC691

/-! Exposes the actual ground replay branch, including results reached
through the existing prepared normalization. Successful certification
of one formula does not certify a different resumed formula. -/
namespace Yulang.I144.C691.Prepared
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open C690.GroundClosure (Fm Closed close packet)
open C690.EntryPoint (beginGround original)
open C691.DirectGround (finish_certified)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open Yulang.I142.C677 (Input raw Declarative raw_models_exact142)
open Yulang.I141.C675 (eraseZeroUniversals)
open CommonEffectPreparedGeneration (prepare)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectClauses (Clause)
open Yulang.I143.C679

theorem prepared_close (f : Fm s) (cs : List (Clause s (Option Empty)))
    (direct : normalise (eraseZeroUniversals f) = none)
    (prepared : normalise (prepare (eraseZeroUniversals f)) = some cs)
    (good : cs.all CertifiedRigid.checked = true) :
    ∃ done : Closed f, close f = some done := by
  have got : ∃ p : C690.GroundClosure.Packet f, packet f = some p ∧ p.cs = cs := by
    unfold packet
    dsimp only
    split
    · rename_i xs h
      rw [direct] at h
      contradiction
    · split
      · rename_i absent
        rw [prepared] at absent
        contradiction
      · rename_i xs found
        exact ⟨_,rfl,Option.some.inj (found.symm.trans prepared)⟩
  obtain ⟨p,recorded,eq⟩ := got
  have checked : p.cs.all CertifiedRigid.checked = true := eq ▸ good
  refine ⟨C690.GroundClosure.finish f p checked,?_⟩
  unfold close
  rw [recorded]
  exact dite_eq_left checked

theorem actual_deferred_close_exact (i : Input s) (inside : F (Program.ground (n := n) i))
    (f : Fm s) (exactModels : ∀ out, f.Holds (extend Empty.elim out) ↔ Declarative i out)
    (prior : beginGround (n := n) i = .deferred (.ground f exactModels))
    (done : Closed f) (found : close f = some done) (out : Computation) :
    Declarative i out ↔ ∃ p ∈ (run (Program.ground (n := n) i)).results, p.Up () out := by
  have yes : test (Program.ground (n := n) i) = true := inside
  simp only [run,yes,ite_true,ground,prior]
  exact finish_certified i f exactModels done found out

theorem actual_return_close_exact (i : Input s) (inside : F (Program.ground (n := n) i))
    (xs : List (C690.Interface.Scheme (Program.ground (n := n) i)))
    (prior : beginGround (n := n) i = .returned xs)
    (done : Closed (raw i)) (found : close (raw i) = some done) (out : Computation) :
    Declarative i out ↔ ∃ p ∈ (run (Program.ground (n := n) i)).results, p.Up () out := by
  have yes : test (Program.ground (n := n) i) = true := inside
  simp only [run,yes,ite_true,ground,prior,found]
  exact fromClosed_indexed i (raw i) (raw_models_exact142 i) done out

end Yulang.I144.C691.Prepared
