import Yulang.StructuralBatchFront
import Yulang.StructuralBatchRows
import Yulang.StructuralBatchShape

/-!
# Factoring mandatory comparisons by constructor

Every pair of endpoints is required. Project its two coordinates
independently, reversing both value and row at arrow arguments.
No nonemptiness or uniqueness assumptions are necessary.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K

theorem pair_cross (ps qs : List (T × T)) :
    Cross (Shape.pair ps).unpack (Shape.pair qs).unpack ↔
      Cross (ps.map Prod.fst) (qs.map Prod.fst) ∧ Cross (ps.map Prod.snd) (qs.map Prod.snd) := by
  simp only [Shape.unpack, Cross, List.forall_mem_map, pair_forced, forall_and]

theorem tag_cross (i : Nat) (xs ys : List T) :
    Cross (Shape.tag i xs).unpack (Shape.tag i ys).unpack ↔ Cross xs ys := by
  simp only [Shape.unpack, Cross, List.forall_mem_map, variant_forced, true_and]

theorem arrow_cross [DecidableEq K] (ps qs : List (T × R × T × R)) :
    Cross (Shape.arrow ps).unpack (Shape.arrow qs).unpack ↔
      rows (qs.map fun z => z.2.1) (ps.map fun z => z.2.1) = true ∧
      rows (ps.map fun z => z.2.2.2) (qs.map fun z => z.2.2.2) = true ∧
      Cross (qs.map Prod.fst) (ps.map Prod.fst) ∧
      Cross (ps.map fun z => z.2.2.1) (qs.map fun z => z.2.2.1) := by
  simp only [Shape.unpack, rows_exact, Cross, List.forall_mem_map, arrow_forced]
  constructor
  · intro h
    exact ⟨fun q hq p hp => (h p hp q hq).1,
      fun p hp q hq => (h p hp q hq).2.1,
      fun q hq p hp => (h p hp q hq).2.2.1,
      fun p hp q hq => (h p hp q hq).2.2.2⟩
  · rintro ⟨u, v, x, y⟩ p hp q hq
    exact ⟨u q hq p hp, v p hp q hq, x q hq p hp, y p hp q hq⟩

end Yulang.StructuralDecisions.Batch
