import Yulang.I144PrunedReplayC692

/-! Generic direct normalization evidence connects the actual replay to
the frozen certified ground closure. -/
namespace Yulang.I144.C692.DirectFamilyCertificate
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.GroundClosure (Fm Closed close packet finish)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectClauses (Clause)
open Core.PresenceGeneration (Comp TyTerm)
open Yulang.I141.C675 (Alternative eraseZeroUniversals solveClause)
open Yulang.I143.C679
open Yulang.I143.C689

theorem closes (f : Fm s) (cs : List (Clause s (Option Empty)))
    (read : normalise (eraseZeroUniversals f) = some cs) (check : cs.all CertifiedRigid.checked = true) :
    ∃ p : Closed f, close f = some p ∧ p.alternatives = cs.flatMap solveClause := by
  have fromRaw : ∃ q : C690.GroundClosure.Packet f, packet f = some q ∧ q.cs = cs := by
    unfold packet
    dsimp only
    split
    · rename_i ds actual
      exact ⟨_,rfl,Option.some.inj (actual.symm.trans read)⟩
    · rename_i none
      rw [read] at none
      contradiction
  obtain ⟨q,arrived,same⟩ := fromRaw
  have known : q.cs.all CertifiedRigid.checked = true := same ▸ check
  refine ⟨finish f q known,?_,?_⟩
  · unfold close
    rw [arrived]
    exact dite_eq_left known
  · change q.cs.flatMap solveClause = _
    rw [same]

def Generates (a : Alternative 1) (out : Computation) : Prop :=
  ∃ rows vals, Comp.le Common.model (a.instantiate rows vals) out

variable {i : SymbolicEntry.Input n}

theorem one_replay_scheme (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty)
    (clause : Clause 1 (Option Empty))
    (read : normalise (eraseZeroUniversals (FamilyResidual.specialize p v)) = some [clause])
    (good : CertifiedRigid.checked clause = true) (singleBranch : C691.GroundPrincipal.noSplit clause = true)
    (inhabited : ∃ out, Typed (Program.family (s := s) i) (FamilyResidual.semanticValuation v) out) :
    ∃ a, (FamilyReplay.replayPacket (s := s) p v).alternatives = [a] ∧
      ∀ out, Typed (Program.family (s := s) i) (FamilyResidual.semanticValuation v) out ↔ Generates a out := by
  obtain ⟨ret,outcome,list⟩ := closes _ [clause] read (by simp [good])
  have alts : ret.alternatives = solveClause clause := by simpa using list
  obtain ⟨out,typed⟩ := inhabited
  obtain ⟨found,mem,_,_,_⟩ := (FamilyReplay.closed_image p v ret out).mp typed
  have nonempty : ret.alternatives ≠ [] := fun none => List.not_mem_nil (none ▸ mem)
  have length : ret.alternatives.length = 1 := Nat.le_antisymm
    (by rw [alts]; exact C691.UniqueWorklist.clause_small clause singleBranch)
    (List.length_pos_of_mem mem)
  obtain ⟨only,singleton⟩ := List.length_eq_one_iff.mp length
  refine ⟨only,?_,?_⟩
  · simp only [FamilyReplay.replayPacket,outcome,dite_eq_right nonempty,FamilyReplay.View.alternatives]
    exact singleton
  · intro other
    simpa only [singleton,List.mem_singleton,exists_eq_left,Generates] using
      (FamilyReplay.closed_image (s := s) p v ret other)

theorem replay_empty_of_no_typing (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty)
    (cs : List (Clause 1 (Option Empty)))
    (read : normalise (eraseZeroUniversals (FamilyResidual.specialize p v)) = some cs)
    (good : cs.all CertifiedRigid.checked = true)
    (none : ∀ out, ¬ Typed (Program.family (s := s) i) (FamilyResidual.semanticValuation v) out) :
    (FamilyReplay.replayPacket (s := s) p v).label = "empty here" := by
  obtain ⟨ret,actual,_⟩ := closes _ cs read good
  have empties : ret.alternatives = [] := by
    cases l : ret.alternatives with
    | nil => rfl
    | cons first rest =>
      have found : first ∈ ret.alternatives := l ▸ List.mem_cons_self
      have held := ret.sound first found (fun _ => Common.rowEmpty) (fun _ => .bottom,fun _ => .bottom)
      exact False.elim (none _ ((FamilyResidual.specialized_exact (s := s) p v _).mp held))
  simp only [FamilyReplay.replayPacket,actual,dite_eq_left empties,FamilyReplay.View.label]

end Yulang.I144.C692.DirectFamilyCertificate
