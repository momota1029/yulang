import Yulang.I143CheckedMasked688

/-! The executable singleton guard is enough for contextual principality
once coverage and admissibility are separately proved. The theorem does
not claim a syntactically unique scheme or polymorphic family read-back. -/
namespace Yulang.I143.C688.MaskedSingleton
open Yulang.I143.C687
open Yulang.I142.C677 (Input)
open ScopedPrincipality (Principal Covers)

theorem self_covers (a : Yulang.I141.C675.Alternative s) : Covers a a := by
  intro r v
  exact ⟨r,v,C679.LetEta.comp_refl _⟩

theorem singleton_principal (i : Input s) (ad : i.Admissible) (ok : CheckedMasked.covered i = true)
    (one : (CheckedMasked.run i).alternatives.length = 1) :
    Principal i (CheckedMasked.run i) := by
  obtain ⟨a,m⟩ := List.length_eq_one_iff.mp one
  apply (CheckedMasked.principal_criterion i ad ok).mpr
  rw [m]
  exact ⟨a,List.mem_cons_self,fun b h => by
    have same := List.mem_singleton.mp h
    subst b
    exact self_covers a⟩

end Yulang.I143.C688.MaskedSingleton
