import Yulang.I144LexicalReuseC691

/-! Actual ground readback when syntax-driven normalization produces
certifiable clauses. This is an implementation lemma and is not a
redefinition of the independent source fragment F. -/
namespace Yulang.I144.C691.DirectGround
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative raw infer)
open Yulang.I141.C675 (eraseZeroUniversals solveClause)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectClauses (Clause)
open Core.PresenceGeneration (extend)
open Yulang.I143.C679
open Yulang.I143.C687

abbrev RawPacket (i : Input s) (cs : List (Clause s (Option Empty))) : Prop :=
  normalise (eraseZeroUniversals (raw i)) = some cs

theorem normalize_to_close (i : Input s) (cs : List (Clause s (Option Empty)))
    (norm : RawPacket i cs) (verified : cs.all CertifiedRigid.checked = true) :
    ∃ closed : C690.GroundClosure.Closed (raw i), C690.GroundClosure.close (raw i) = some closed := by
  have packet : ∃ p : C690.GroundClosure.Packet (raw i),
      C690.GroundClosure.packet (raw i) = some p ∧ p.cs = cs := by
    unfold C690.GroundClosure.packet
    dsimp only
    split
    · rename_i ds eq
      exact ⟨_,rfl,Option.some.inj (eq.symm.trans norm)⟩
    · rename_i no
      rw [norm] at no
      contradiction
  obtain ⟨p,somePacket,eq⟩ := packet
  have good : p.cs.all CertifiedRigid.checked = true := by rw [eq]; exact verified
  unfold C690.GroundClosure.close
  rw [somePacket]
  change ∃ closed, (if check : p.cs.all CertifiedRigid.checked = true then
      some (C690.GroundClosure.finish (raw i) p check) else none) = some closed
  exact ⟨C690.GroundClosure.finish (raw i) p good,dite_eq_left good⟩

theorem finish_certified (i : Input s) (f : C690.GroundClosure.Fm s)
    (models : ∀ out, f.Holds (extend Empty.elim out) ↔ Declarative i out)
    (closed : C690.GroundClosure.Closed f) (h : C690.GroundClosure.close f = some closed)
    (out : Computation) :
    Declarative i out ↔
      ∃ a ∈ (ofLegacy (C690.EntryPoint.finishGround (n := n) i f models)).results, a.Up () out := by
  unfold C690.EntryPoint.finishGround
  split
  · rename_i impossible
    constructor
    · intro typed
      exact False.elim (LiteralCallReject.check_exact_negative i impossible ⟨out,typed⟩)
    · simp [ofLegacy,Outcome.results]
  · rw [h]
    exact fromClosed_indexed i f models closed out

theorem begin_direct (i : Input s) (ad : i.Admissible) (cs : List (Clause s (Option Empty)))
    (normalized : RawPacket i cs) :
    C690.EntryPoint.beginGround (n := n) i = .deferred (C690.EntryPoint.original (.ground i)) ∨
      ∃ xs, C690.EntryPoint.beginGround (n := n) i = .returned xs := by
  have direct : infer i = (match cs.flatMap solveClause with
    | [] => .rejected
    | a::as => .inferred (a::as)) := by
    simp only [infer,ad.1,ad.2,ite_true,normalized]
    cases cs.flatMap solveClause <;> rfl
  cases cases : cs.flatMap solveClause with
  | nil =>
    have rejected : infer i = .rejected := direct.trans (by simp [cases])
    left
    simp [C690.EntryPoint.beginGround,ad,Yulang.I143.C678.resume,rejected]
  | cons a as =>
    have inferred : infer i = .inferred (a::as) := direct.trans (by simp [cases])
    right
    unfold C690.EntryPoint.beginGround
    split
    · have same : Yulang.I143.C678.resume i = .inferred (a::as) := by
        simp [Yulang.I143.C678.resume,inferred]
      split
      · exact ⟨_,rfl⟩
      · rename_i f h
        rw [same] at h
        contradiction
      · rename_i nonempty deferred
        exact False.elim (nonempty a as same)
    · contradiction

theorem direct_exact (i : Input s) (inside : F (Program.ground (n := n) i)) (ad : i.Admissible)
    (cs : List (Clause s (Option Empty))) (normalized : RawPacket i cs)
    (verified : cs.all CertifiedRigid.checked = true) (out : Computation) :
    Declarative i out ↔ ∃ a ∈ (run (Program.ground (n := n) i)).results, a.Up () out := by
  obtain ⟨cerr,checked⟩ := normalize_to_close i cs normalized verified
  have inside' : test (Program.ground (n := n) i) = true := inside
  simp only [run,inside',ite_true,ground]
  rcases begin_direct (n := n) i ad cs normalized with old | ⟨xs,old⟩
  · rw [old]
    exact finish_certified i _ (Yulang.I142.C677.raw_models_exact142 i) cerr checked out
  · rw [old,checked]
    exact fromClosed_indexed i _ (Yulang.I142.C677.raw_models_exact142 i) cerr out

theorem singleton_principal {i : Program s n} (stage : Outcome i)
    (a : Scheme i) (single : stage.results = [a])
    (exactness : ∀ v out, Typed i v out ↔ ∃ b ∈ stage.results, b.Up v out) :
    ∀ v out, Typed i v out ↔ a.Up v out := by
  intro v out
  simpa [single] using exactness v out

end Yulang.I144.C691.DirectGround
