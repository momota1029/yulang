import Yulang.SignedSupport
import Yulang.LeafExtension
import Yulang.CutProgram

/-!
# A successful intersection check for both sides of a default cut

A client can compute lower bounds (including the result of an element
read) during its run. The support bits describe only the final run.
The prior cut need not have the same upper bounds or the same bits.
-/
namespace Yulang.UnifiedInference.SignedCut

open SccProjection SccProjection.Region SccProjection.Upper
open CutObservers BoundSupport SignedSupport

variable {I H A : Type} {n : Nat}

-- An observation of the constructor at each site can be made on
-- either partition. The observation may itself return a predicate
-- on the answer (e.g. a display check or a condition on latent rows).
theorem heads {root : I → I} {added : I → I → Prop}
    (head : I → Option H)
    (leaves : ∀ x y, added x y → head (root x) = none ∧ head (root y) = none)
    (pick : I → I) (valid : ∀ x, LeafExtension.Together root added x (pick x)) :
    (fun x => head (root (pick x))) = (fun x => head (root x)) := by
  funext x
  exact (LeafExtension.same_head head leaves (valid x)).symm

-- A delayed destination contributes no positive latent arrow through
-- its structural interface when a leaf contributes the empty list.
theorem no_extra {R : Type} (latent : Option H → List R) (empty : latent none = [])
    (head : I → Option H) (targets : List I)
    (leaf : ∀ x ∈ targets, head x = none) :
    targets.flatMap (fun x => latent (head x)) = [] := by
  induction targets with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, leaf x (by simp), empty, List.nil_append]
    exact ih fun y h => leaf y (List.mem_cons_of_mem x h)

def ports (lo : A → Nat → Lower) (out : A × (Nat → Cap)) (i : Nat) : Port Lower :=
  ⟨lo out.1 i, out.2 i, false, false⟩

theorem passed (lo : A → Nat → Lower) (test : A → Prop) (out : A × (Nat → Cap))
    {pos neg : Bits} (l : Covers n (positive Lower.empty (ports lo out)) pos)
    (h : Covers n (capped (ports lo out)) neg) :
    Program.passes n lo test out ↔ test out.1 ∧
      (indices n (both pos neg)).find? (rejected SignedSupport.fits true (ports lo out)) = none := by
  rw [first_failure l h fits_empty, List.find?_eq_none]
  apply and_congr_right
  intro _
  simp only [List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases eq : out.2 i <;> simp [Accepts, rejected, ports, eq, SignedSupport.fits]

theorem single {read dirty : Nat → Prop} {f g : Graph} {u v : Nat → Cap}
    (p : Program n read dirty A) (sz : g.size = n)
    (ok : Bounded g) (a : Paired read dirty f g u v)
    (lo : A → Nat → Lower) (test : A → Prop) {pos neg : Bits}
    (l : Covers n (positive Lower.empty (ports lo (p.run g v))) pos)
    (h : Covers n (capped (ports lo (p.run g v))) neg) :
    (Program.passes n lo test (p.run f u) ∧ Program.passes n lo test (p.run g v)) ↔
      test (p.run g v).1 ∧ (indices n (both pos neg)).find?
        (rejected SignedSupport.fits true (ports lo (p.run g v))) = none :=
  (p.single sz ok a lo test).trans (passed lo test _ l h)

end Yulang.UnifiedInference.SignedCut
