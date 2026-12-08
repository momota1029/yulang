import Yulang.I144FamilyCompositionC690

/-! Exact readback on the two verified components of the frozen
interface. These conditions are implementation invariants and are not
part of the source fragment. -/
namespace Yulang.I144.C690.LocalExactness
open Fragment (Program)
open Interface (Outcome Typed Scheme)
open Core.PresenceGeneration (Comp extend)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C689
open EntryPoint

theorem exact_closed_ground (i : Input s) (f : GroundClosure.Fm s)
    (model : ∀ c : Computation, f.Holds (extend Empty.elim c) ↔ Declarative i c)
    (done : GroundClosure.Closed f) (out : Computation) :
    Declarative i out ↔
      ∃ a ∈ (fromClosed (n := n) i f model done).results, a.Up () out := by
  constructor
  · intro typed
    obtain ⟨a,mem,r,v,eq⟩ := done.completeness out ((model out).mpr typed)
    unfold fromClosed
    split
    · rename_i empty
      rw [empty] at mem
      exact False.elim (List.not_mem_nil mem)
    · let tagged : {x // x ∈ done.alternatives} := ⟨a,mem⟩
      refine ⟨_,List.mem_map.mpr ⟨tagged,by simp,rfl⟩,⟨r,v⟩,?_⟩
      exact ⟨eq.1.1,eq.2.1⟩
  · rintro ⟨a,_,covered⟩
    exact Rejection.up_sound (Program.ground (n := n) i) a () out covered

theorem actual_family_exact (i : SymbolicEntry.Input n) (p : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := s) (.family i) = .symbolic p)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (familyScheme i p ret).Up v out := by
  change FamilySemantics.Typed i.table i.ast v out ↔ _
  have view : OuterSymbolic.infer (s := 1) (.family i) = .symbolic p :=
    (OuterSymbolic.return_exact (s := 1) i p).mpr ((OuterSymbolic.return_exact i p).mp ret)
  exact (FamilySemantics.legacy_exact i p view v out).trans
    ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩

theorem checked_return_sound {table : List (Yulang.I143.C688.SymbolicCenter.Ref n)}
    {t : Yulang.I141.C675.Resolved 1} (checked : FamilyComposition.Certified table t)
    (v : Fin n → Common.Ty) :
    FamilySemantics.Typed table t v (checked.code.read v) :=
  (checked.proof v _).mpr (Yulang.I143.C679.LetEta.comp_refl _)

end Yulang.I144.C690.LocalExactness
