import Yulang.DemandBuildForm

/-!
# Scope of an open form in a shared graph

Two valuations may differ arbitrarily on cells that have yet to be
allocated. A closed port reads the same concrete computation from both.
For a stable form the truth of its guard is also independent of those cells.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d m n : Nat} {ι K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "P" => Port (ι ⊕ Nat) d K
local notation "F" => Form (ι ⊕ Nat) d K

def Agree (n : Nat) (v w : (ι ⊕ Nat) → C) : Prop :=
  (∀ i, v (.inl i) = w (.inl i)) ∧ ∀ j, j < n → v (.inr j) = w (.inr j)

variable {v w : (ι ⊕ Nat) → Comp (model d K)}

theorem Agree.weaken (h : Agree n v w) (le : m ≤ n) : Agree m v w :=
  ⟨h.1, fun j hj => h.2 j (Nat.lt_of_lt_of_le hj le)⟩

private theorem binary_eq {α : Type} (f : α → α → α) {a b c d : α}
    (h : a = b) (e : c = d) : f a c = f b d := by rw [h, e]

variable [DecidableEq K]

def Closed (n : Nat) (p : P) : Prop :=
  ∀ v w, Agree n v w → p.read v = p.read w

def Stable (n : Nat) (p : F) : Prop :=
  Closed n p.port ∧ ∀ v w, Agree n v w →
    (p.guard.Holds (Test.Holds v) ↔ p.guard.Holds (Test.Holds w))

variable {a : Port (ι ⊕ Nat) d K} {p q g : Form (ι ⊕ Nat) d K}

theorem Closed.weaken (h : Closed n a) (le : n ≤ m) : Closed m a :=
  fun v w e => h v w (e.weaken le)

theorem Stable.weaken (h : Stable n p) (le : n ≤ m) : Stable m p :=
  ⟨h.1.weaken le, fun v w e => h.2 v w (e.weaken le)⟩

theorem Closed.out (h : Closed n a) (e : Agree n v w) : a.out.read v = a.out.read w :=
  congrArg Prod.fst (h v w e)

theorem Closed.fx (h : Closed n a) (e : Agree n v w) : a.fx.read v = a.fx.read w :=
  congrArg Prod.snd (h v w e)

theorem Closed.clean (h : Closed n a) : Closed n a.clean :=
  fun _ _ e => Prod.ext (h.out e) rfl

theorem Closed.ref (i : Nat) (h : i < n) :
    Closed n (⟨.slot (.inr i), .slot (.inr i)⟩ : P) :=
  fun _ _ e => e.2 i h

theorem Closed.slot (i : ι) :
    Closed n (⟨.slot (.inl i), .slot (.inl i)⟩ : P) :=
  fun _ _ e => e.1 i

theorem Closed.constant (c : C) : Closed n (Port.constant c : P) :=
  fun _ _ _ => rfl

theorem Closed.test (h : Closed n a) (e : Agree n v w) (c : C) :
    (a.test c).Holds (Test.Holds v) ↔ (a.test c).Holds (Test.Holds w) := by
  rw [Port.test_iff, Port.test_iff, h _ _ e]

theorem Closed.test_out (h : Closed n a) (e : Agree n v w) (t : Ty d K) :
    (a.out.test t).Holds (Test.Holds v) ↔ (a.out.test t).Holds (Test.Holds w) := by
  rw [Output.test_iff, Output.test_iff, h.out e]

theorem Stable.pure (t : Ty d K) : Stable n (Form.pure t : F) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem Stable.tag {l : Nat} (hx : Stable n p) : Stable n (p.tag l) :=
  ⟨fun _ _ e => Prod.ext (congrArg (Ty.variant l) (hx.1.out e)) (hx.1.fx e), hx.2⟩

theorem Stable.wrap {b : RowInference.Boundary K (Fin d)} (hx : Stable n p) :
    Stable n (p.wrap b) :=
  ⟨fun _ _ e => Prod.ext (hx.1.out e)
    (congrArg (b.row (RowInference.signedAlgebra d K)) (hx.1.fx e)), hx.2⟩

theorem Stable.beta (hx : Stable n p) (hy : Stable n q) : Stable n (p.beta q) := by
  refine ⟨hy.1, fun v w e => ?_⟩
  simp only [Form.beta, Circuit.conj_iff, hx.2 _ _ e, hy.2 _ _ e]

variable [DecidableEq ι]

theorem combine_eq {x y : Footprint (ι ⊕ Nat) d K}
    (hx : x.read v = x.read w) (hy : y.read v = y.read w) :
    (x.combine y).read v = (x.combine y).read w := by
  unfold Footprint.combine
  split
  · exact hy
  · exact hx
  · split
    · exact hx
    · exact binary_eq List.append hx hy
  · exact binary_eq List.append hx hy

omit [DecidableEq K] in
theorem merge_eq {x y : Output (ι ⊕ Nat) d K}
    (hx : x.read v = x.read w) (hy : y.read v = y.read w) :
    (x.merge y).read v = (x.merge y).read w := by
  unfold Output.merge
  split
  · split
    · exact hx
    · exact binary_eq Ty.union hx hy
  · exact binary_eq Ty.union hx hy

theorem Stable.together {out : Output (ι ⊕ Nat) d K} (hx : Stable n p) (hy : Stable n q)
    (ho : ∀ v w, Agree n v w → out.read v = out.read w) :
    Stable n (p.together q out) := by
  refine ⟨fun v w e => Prod.ext (ho v w e) (combine_eq (hx.1.fx e) (hy.1.fx e)), ?_⟩
  intro v w e
  simp only [Form.together, Circuit.conj_iff, hx.2 _ _ e, hy.2 _ _ e]

theorem Stable.pair (hx : Stable n p) (hy : Stable n q) :
    Stable n (p.together q (.pair p.port.out q.port.out)) :=
  hx.together hy fun _ _ e => binary_eq Ty.pair (hx.1.out e) (hy.1.out e)

theorem Stable.fst (hx : Stable n p) (hy : Stable n q) : Stable n (p.together q p.port.out) :=
  hx.together hy fun _ _ e => hx.1.out e

theorem Stable.snd (hx : Stable n p) (hy : Stable n q) : Stable n (p.together q q.port.out) :=
  hx.together hy fun _ _ e => hy.1.out e

theorem Stable.letE (hx : Stable n p) (hy : Stable n q) : Stable n (p.together q q.port.out) :=
  hx.snd hy

theorem Stable.request {sig : Signature M K} (hx : Stable n p) :
    Stable n (Form.request sig p) := by
  refine ⟨?_, ?_⟩
  · intro v w e
    unfold Form.request Port.read
    exact Prod.ext rfl (combine_eq (hx.1.fx e) rfl)
  · intro v w e
    rw [Form.request, Circuit.conj_iff, Circuit.conj_iff]
    exact and_congr (hx.2 _ _ e) (hx.1.test_out e sig.input)

theorem Stable.branch (hg : Stable n g) (hx : Stable n p) (hy : Stable n q) :
    Stable n (g.branch p q) := by
  refine ⟨fun _ _ e => Prod.ext (merge_eq (hx.1.out e) (hy.1.out e))
    (combine_eq (hg.1.fx e) (combine_eq (hx.1.fx e) (hy.1.fx e))), ?_⟩
  intro v w e
  simp only [Form.branch, Circuit.conj_iff, hg.2 _ _ e, hx.2 _ _ e, hy.2 _ _ e, hg.1.test_out e]

theorem Stable.handler {k : K} (hg : Stable n g) (hx : Stable n p) (hy : Stable n q) :
    Stable n (Form.handler k g p q) := by
  refine ⟨?_, ?_⟩
  · intro v w e
    have mask : (g.port.fx.mask k).read v = (g.port.fx.mask k).read w := by
      rw [Footprint.read, Footprint.read, hg.1.fx e]
    exact Prod.ext (merge_eq (hx.1.out e) (hy.1.out e))
      (combine_eq mask (combine_eq (hx.1.fx e) (hy.1.fx e)))
  · intro v w e
    simp only [Form.handler, Circuit.conj_iff, hg.2 _ _ e, hx.2 _ _ e, hy.2 _ _ e]

end Yulang.Demand.Interface.Dag
