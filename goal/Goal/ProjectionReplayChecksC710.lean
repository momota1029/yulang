import Goal.SourceModelDepth
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProjectionReplayChecksC710

open SourceModelDepth

def probeModel (n : Nat) : Bool :=
  match MixedMono.emit (n := MixedMono.bodyWidth root (program n)) root
      (MixedMono.bank root (program n)) [] 0 (program n) with
  | none => false
  | some p => LexicalWitness.checksReplayRecord ⟨_,p.bounds,p.body⟩

def accepted (e : Expr) : Bool :=
  match Impl.infer root e with
  | .ok _ => true
  | .error _ => false

-- Before the replay proposal, these depth-2 through depth-4 cases
-- had finite models but both the bare and lambda-wrapped entries refused.
#guard (List.range' 2 3).all probeModel
#guard (List.range' 2 3).all (fun n => accepted (program n))
#guard (List.range' 2 3).all (fun n => accepted (.lam (program n)))

theorem depth_two_is_typed : Typing root (program 2) .unit := program_typed 2

theorem any_public_depth_two_return_covers (s : Scheme) (result : Impl.infer root (program 2) = .ok s)
    (t : MonoTy) (typed : Typing root (program 2) t) : ∃ u, s.Instance u ∧ Subtype u t :=
  ApplyPrincipal.returned_is_principal _ _ _ result t typed

theorem actual_depth_two_slot_budget {N : Nat} (bank cap : Nat) (p : Lexical.Packet N)
    (actual : MixedMono.emit root bank [] 0 (program 2) = some p) :
    (∃ a : Lexical.Assignment N, Intro.Compatible a ∧ SharedMono.BoundModel a p.bounds ∧
      ∀ mode i, GroundCheck.nodeCount (a mode i) ≤ cap) ↔ 7 ≤ cap :=
  exact_budget bank 2 cap p actual

#print axioms depth_two_is_typed
#print axioms any_public_depth_two_return_covers
#print axioms actual_depth_two_slot_budget
end Yulang.Goal.ProjectionReplayChecksC710
