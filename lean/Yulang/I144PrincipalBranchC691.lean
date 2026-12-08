import Yulang.I144BranchProvenanceC691

/-! A certified, source-exact branch with one solver alternative determines
a principal scheme of the *actual* ground output, even when that output
also includes alternatives from other branches. -/
namespace Yulang.I144.C691.PrincipalBranch
open C690.Fragment (Program F test)
open C690.EntryPoint (fromClosed finishGround)
open C690.Interface (Typed)
open C691.DirectGround (RawPacket normalize_to_close begin_direct)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise normalise_exact Satisfiable)
open CommonEffectClauses (Clause)
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (Comp extend)
open Yulang.I141.C675 (Alternative eraseZeroUniversals solveClause)
open Yulang.I142.C677 (Input Declarative raw raw_models_exact142)
open Yulang.I143.C679
open Yulang.I143.C687

theorem from_closed_member (i : Input s) (f : C690.GroundClosure.Fm s)
    (models : ∀ out, f.Holds (extend Empty.elim out) ↔ Declarative i out)
    (closed : C690.GroundClosure.Closed f) (a : Alternative s) (m : a ∈ closed.alternatives) :
    ∃ p ∈ (ofLegacy (fromClosed (n := n) i f models closed)).results,
      ∀ out, p.Up () out ↔ ∃ r v, Comp.le Common.model (a.instantiate r v) out := by
  have ne : closed.alternatives ≠ [] := fun eq => List.not_mem_nil (eq ▸ m)
  unfold fromClosed
  rw [dite_eq_right ne]
  let entry : {a // a ∈ closed.alternatives} := ⟨a,m⟩
  let old := C690.EntryPoint.groundScheme (n := n) i entry.val (fun r v =>
    (models (entry.val.instantiate r v)).mp (closed.sound entry.val entry.property r v))
  refine ⟨lift old,?_,?_⟩
  · change lift old ∈ (closed.alternatives.attach.map _).map lift
    exact List.mem_map.mpr ⟨old,List.mem_map.mpr ⟨entry,List.mem_attach _ _,rfl⟩,rfl⟩
  · intro out
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,p.2,h⟩,fun ⟨r,v,h⟩ => ⟨(r,v),h⟩⟩

theorem packet_direct_alternatives (i : Input s) (cs : List (Clause s (Option Empty)))
    (norm : RawPacket i cs) (good : cs.all CertifiedRigid.checked = true) :
    ∃ closed : C690.GroundClosure.Closed (raw i),
      C690.GroundClosure.close (raw i) = some closed ∧ closed.alternatives = cs.flatMap solveClause := by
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
  have check : p.cs.all CertifiedRigid.checked = true := eq ▸ good
  refine ⟨C690.GroundClosure.finish (raw i) p check,?_,?_⟩
  · unfold C690.GroundClosure.close
    rw [somePacket]
    exact dite_eq_left check
  · change p.cs.flatMap solveClause = _
    rw [eq]

theorem direct_member (i : Input s) (inside : F (Program.ground (n := n) i)) (ad : i.Admissible)
    (cs : List (Clause s (Option Empty))) (norm : RawPacket i cs)
    (good : cs.all CertifiedRigid.checked = true) (a : Alternative s) (ma : a ∈ cs.flatMap solveClause)
    (typed : ∃ out, Declarative i out) :
    ∃ p ∈ (run (Program.ground (n := n) i)).results,
      ∀ out, p.Up () out ↔ ∃ r v, Comp.le Common.model (a.instantiate r v) out := by
  obtain ⟨closed,hclosed,alts⟩ := packet_direct_alternatives i cs norm good
  have emp : LiteralCallReject.check i ≠ true :=
    fun yes => LiteralCallReject.check_exact_negative i yes typed
  have inside' : test (Program.ground (n := n) i) = true := inside
  simp only [run,inside',ite_true,ground]
  have m : a ∈ closed.alternatives := alts ▸ ma
  have w := from_closed_member (n := n) i (raw i) (raw_models_exact142 i) closed a m
  rcases begin_direct (n := n) i ad cs norm with old | ⟨xs,old⟩
  · rw [old]
    simp only [C690.EntryPoint.original,finishGround,dite_eq_right emp,hclosed]
    exact w
  · rw [old,hclosed]
    exact w

theorem selected_principal (i : Input s) (inside : F (Program.ground (n := n) i)) (ad : i.Admissible)
    (cs left right : List (Clause s (Option Empty))) (norm : RawPacket i cs)
    (good : cs.all CertifiedRigid.checked = true) (whole : cs = left ++ right)
    (selected : Formula s (Option Empty))
    (selectedNorm : normalise (eraseZeroUniversals selected) = some left)
    (exactModels : ∀ out, selected.Holds (extend Empty.elim out) ↔ Declarative i out)
    (typed : ∃ out, Declarative i out) (a : Alternative s)
    (one : left.flatMap solveClause = [a]) :
    ∃ p ∈ (run (Program.ground (n := n) i)).results, ∀ out, Declarative i out ↔ p.Up () out := by
  have ma : a ∈ cs.flatMap solveClause := by rw [whole,List.flatMap_append,one]; simp
  obtain ⟨p,mem,shape⟩ := direct_member (n := n) i inside ad cs norm good a ma typed
  refine ⟨p,mem,?_⟩
  intro out
  constructor
  · intro t
    have held := (exactModels out).mpr t
    have clean := (Yulang.I141.C676.erase_zero_universals_exact selected _).mpr held
    obtain ⟨c,member,sat⟩ := (normalise_exact _ _ selectedNorm _).mpr clean
    have cm : c ∈ cs := by rw [whole]; exact List.mem_append_left _ member
    obtain ⟨candidate,mc,r,v,equiv⟩ := CertifiedRigid.checked_readback c
      (List.all_eq_true.mp good c cm) out sat
    have m : candidate ∈ left.flatMap solveClause := List.mem_flatMap.mpr ⟨c,member,mc⟩
    have eq : candidate = a := by simpa only [one,List.mem_singleton] using m
    subst candidate
    exact (shape out).mpr ⟨r,v,⟨equiv.1.1,equiv.2.1⟩⟩
  · exact indexed_up_sound (Program.ground (n := n) i) p () out

end Yulang.I144.C691.PrincipalBranch
