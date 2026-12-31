import Yulang.OpenFront
import Yulang.OpenShape
import Yulang.StructuralForced

/-!
# Projecting an open comparison through homogeneous constructors

The same valuation interprets every projected term and both rows
of every arrow. Input rows and values reverse direction together.
The structural weight counts type nodes and excludes row lengths.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural
open StructuralDecisions (pair_forced variant_forced arrow_forced)
open TypeSimplification (nodes)

variable {m d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)
local notation "R" => RowTerm (Fin m)

section
variable (ρ : Fin m → Comp (model d K))

def RowCross (xs ys : List R) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ ys, RowLe (a.eval (model d K) ρ) (b.eval (model d K) ρ)

private theorem value_pair (x y : T) :
    value ρ (.pair x y) = .pair (value ρ x) (value ρ y) := rfl

private theorem value_tag (i : Nat) (x : T) :
    value ρ (.variant i x) = .variant i (value ρ x) := rfl

private theorem value_arrow (x : T) (r : R) (y : T) (s : R) :
    value ρ (.arrow x r y s) =
      .arrow (value ρ x) (r.eval (model d K) ρ) (value ρ y) (s.eval (model d K) ρ) := rfl

theorem pair_cross (ps qs : List (T × T)) :
    Cross ρ (Shape.pair ps).unpack (Shape.pair qs).unpack ↔
      Cross ρ (ps.map Prod.fst) (qs.map Prod.fst) ∧
      Cross ρ (ps.map Prod.snd) (qs.map Prod.snd) := by
  simp only [Shape.unpack, Cross, List.forall_mem_map, value_pair, pair_forced, forall_and]

theorem tag_cross (i : Nat) (xs ys : List T) :
    Cross ρ (Shape.tag i xs).unpack (Shape.tag i ys).unpack ↔ Cross ρ xs ys := by
  simp only [Shape.unpack, Cross, List.forall_mem_map, value_tag, variant_forced, true_and]

theorem arrow_cross (ps qs : List (T × R × T × R)) :
    Cross ρ (Shape.arrow ps).unpack (Shape.arrow qs).unpack ↔
      RowCross ρ (qs.map fun z => z.2.1) (ps.map fun z => z.2.1) ∧
      RowCross ρ (ps.map fun z => z.2.2.2) (qs.map fun z => z.2.2.2) ∧
      Cross ρ (qs.map Prod.fst) (ps.map Prod.fst) ∧
      Cross ρ (ps.map fun z => z.2.2.1) (qs.map fun z => z.2.2.1) := by
  simp only [Shape.unpack, Cross, RowCross, List.forall_mem_map, value_arrow]
  constructor
  · intro h
    have sub (p) (hp : p ∈ ps) (q) (hq : q ∈ qs) :=
      (arrow_forced ..).mp (h p hp q hq)
    exact ⟨fun q hq p hp => (sub p hp q hq).1,
      fun p hp q hq => (sub p hp q hq).2.1,
      fun q hq p hp => (sub p hp q hq).2.2.1,
      fun p hp q hq => (sub p hp q hq).2.2.2⟩
  · rintro ⟨u, v, x, y⟩ p hp q hq
    exact (arrow_forced ..).mpr ⟨u q hq p hp, v p hp q hq, x q hq p hp, y p hp q hq⟩

end

theorem pair_weight (ps : List (T × T)) :
    weight (Shape.pair ps).unpack =
      ps.length + weight (ps.map Prod.fst) + weight (ps.map Prod.snd) := by
  rw [Shape.unpack]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

theorem tag_weight (i : Nat) (ts : List T) :
    weight (Shape.tag i ts).unpack = ts.length + weight ts := by
  rw [Shape.unpack]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

theorem arrow_weight (ps : List (T × R × T × R)) :
    weight (Shape.arrow ps).unpack =
      ps.length + weight (ps.map Prod.fst) + weight (ps.map fun x => x.2.2.1) := by
  rw [Shape.unpack]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

end Yulang.OpenGraph
