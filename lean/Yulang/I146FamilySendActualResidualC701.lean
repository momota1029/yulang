import Yulang.I146FamilySendPublicC701

namespace Yulang.I146.C701.Send

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program F)
open C690.Interface (Scheme Typed)
open C695 (Receipt)
open C695.FamilyHandoff (run start fixed_family authentic_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I146.C701.FamilyData (toLayer expandedSlices)
 
variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem declared_indices_are_not_artificially_identified (p : Sites table)
    (inside : F (Program.family (s := 1) p.input)) :
    let i : Program 1 n := .family p.input
    ∃ (receipt : Receipt i) (r : Readback (Port n)),
      run (s := 1) p.input = .resumed receipt ∧ start (s := 1) p.input = .deferred receipt.before ∧ dataFirst i = some r ∧
      ∀ v out,
        (receipt.before.Holds v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) ∧
        (receipt.plan.Up v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) := by
  obtain ⟨receipt,ran,first,exact⟩ := fixed_family p.input inside
  obtain ⟨r,compiled,proof⟩ := all_source_sends_are_checked p
  refine ⟨receipt,r,ran,first,compiled,fun v out => ?_⟩
  have q := (C690.Rejection.deferred_models receipt.before v out).trans (proof v out)
  exact ⟨q,((authentic_models p.input receipt ran).2 v out).symm.trans q⟩

def richerFamilySlices : Layer := combine expandedSlices (toLayer alignedCertificate)

def separate : List (SymbolicCenter.Ref 2) := [⟨93,1⟩,⟨71,0⟩,⟨71,0⟩]

def distinctNumericSites : Sites separate := ⟨1,2,⟨71,0⟩,rfl,rfl⟩

theorem distinct_numeric_sites_have_actual_readback :
    ∃ r : Readback (Port 2),
      dataFirst (Program.family (s := 1) distinctNumericSites.input) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) distinctNumericSites.input) v out ↔
        ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out :=
  all_source_sends_are_checked distinctNumericSites

theorem actual_named_send_uses_the_shared_certificate :
    alignmentTest C690.Controls.send = true ∧
      richerFamilySlices.test (Program.family (s := 1) C690.Controls.send) = true := ⟨rfl,rfl⟩

theorem composed_actual_send_gives_one_scheme (i : SymbolicEntry.Input n) (h : alignmentTest i = true) :
    let j : Program 1 n := .family i
    ∃ a : Scheme j, advance richerFamilySlices j (prepare j) = .returned [a] ∧
      ∀ v out, (C690.EntryPoint.original j).Holds v out ↔ a.Up v out := by
  let j : Program 1 n := .family i
  have accepted : richerFamilySlices.test j = true := by
    change (expandedSlices.test j || alignmentTest i) = true
    simp only [h,Bool.or_true]
  have got := task_support_makes_single_checked_result richerFamilySlices j (prepare j)
    (C690.EntryPoint.original j) rfl accepted
  exact ⟨richerFamilySlices.scheme j accepted,got.1,got.2⟩

end Yulang.I146.C701.Send
