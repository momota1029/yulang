import Yulang.SccScalarBound

/-!
# Upper bounds on scalar uses

A use accepts tags in the downward closure of its mask. In addition to
testing individual tags we ask whether there was *any* scalar demand.
This separates no upper bound from even the largest explicit mask.
The rank counts allowed tags and charges one extra unit for a possible
change of representation without a change in meaning.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper

open Region (Lower)

abbrev Cap := Option Lower

def meetLower (x y : Lower) : Lower :=
  ⟨Lower.canonical (Lower.downward x.scalars &&& Lower.downward y.scalars),
    x.unit && y.unit, x.range && y.range⟩

def meet : Cap → Cap → Cap
  | some x, some y => some (meetLower x y)
  | x, y => x.or y

def Allows : Cap → Option Lower.Tag → Prop
  | none, _ => True
  | some _, none => False
  | some x, some t => x.Has t

namespace Bits

abbrev Mask := BitVec 8

def implied (x : Mask) := if x.getLsbD 4 then 9#8 else if x.getLsbD 3 then 1#8 else 0#8
def down (x : Mask) := x ||| implied x
def normal (x : Mask) := x &&& ~~~(implied x)

theorem down_eq : down = Lower.downward := rfl
theorem normal_eq : normal = Lower.canonical := rfl

def inter (x y : Mask) := normal (down x &&& down y)

private theorem down_norm : ∀ x, down (normal x) = down x := by decide +kernel
private theorem norm_down : ∀ x, normal (down x) = normal x := by decide +kernel

private def Closed (x : Mask) :=
  (x.getLsbD 4 → x.getLsbD 3 = true) ∧ (x.getLsbD 3 → x.getLsbD 0 = true)

private theorem closed : ∀ x, Closed (down x) := by unfold Closed; decide +kernel
private theorem fixed : ∀ x, Closed x → down x = x := by unfold Closed; decide +kernel

theorem inter_down (x y : Mask) : down (inter x y) = down x &&& down y := by
  rw [inter, down_norm]
  apply fixed
  obtain ⟨a,b⟩ := closed x
  obtain ⟨c,d⟩ := closed y
  simp only [Closed,BitVec.getLsbD_and,Bool.and_eq_true]
  exact ⟨fun h => ⟨a h.1,c h.2⟩,fun h => ⟨b h.1,d h.2⟩⟩

theorem inter_normal (x y : Mask) : normal (inter x y) = inter x y := by
  rw [← norm_down (inter x y),inter_down]
  rfl

private def count (x : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => count x n + (x.getLsbD n).toNat

private theorem counted (x y : Mask) (n : Nat) :
    count (x &&& y) n ≤ count x n ∧
    (count (x &&& y) n = count x n →
      ∀ i < n, (x &&& y).getLsbD i = x.getLsbD i) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have flag (a b : Bool) :
        (a && b).toNat ≤ a.toNat ∧ ((a && b).toNat = a.toNat → (a && b) = a) := by
      cases a <;> cases b <;> decide
    obtain ⟨le,same⟩ := flag (x.getLsbD n) (y.getLsbD n)
    rw [count,count,BitVec.getLsbD_and]
    refine ⟨Nat.add_le_add ih.1 le,fun eq i hi => ?_⟩
    by_cases e : i = n
    · subst i; rw [BitVec.getLsbD_and]; exact same (by omega)
    exact ih.2 (by omega) i (by omega)

def score (x : Mask) := count (down x) 8 + (if normal x = x then 0 else 1)

theorem score_lt (x y : Mask) (ne : inter x y ≠ x) : score (inter x y) < score x := by
  unfold score
  rw [inter_normal,ite_eq_left rfl,inter_down]
  obtain ⟨le,same⟩ := counted (down x) (down y) 8
  split
  · rename_i norm
    have diff : count (down x &&& down y) 8 ≠ count (down x) 8 := fun eq => ne (by
      rw [inter,BitVec.eq_of_getLsbD_eq (same eq),norm_down,norm])
    omega
  · omega

theorem full : ∀ x, score x ≤ 9 := by decide +kernel

theorem known : ∀ x : Mask, x.toNat < 32 → normal x = x → score x ≤ 5 := by
  decide +kernel

end Bits

theorem normal_meet (x y : Lower) : (meetLower x y).Normal := Bits.inter_normal _ _

theorem has_meet (x y : Lower) (t : Lower.Tag) :
    (meetLower x y).Has t ↔ x.Has t ∧ y.Has t := by
  cases t with
  | scalar i =>
    change (Bits.down (Bits.inter x.scalars y.scalars)).getLsbD i = true ↔ _
    rw [Bits.inter_down, BitVec.getLsbD_and, Bool.and_eq_true]
    rfl
  | unit | range => exact Bool.and_eq_true_iff

theorem allows_meet (x y : Cap) (t : Option Lower.Tag) :
    Allows (meet x y) t ↔ Allows x t ∧ Allows y t := by
  cases x <;> cases y <;> cases t <;> simp [meet, Allows, Option.or, has_meet]

/-- This is the comparison used to reject an inconsistent lower bound.
Normality is needed only for the representation equality on the left. -/
theorem fits {x : Lower} (h : x.Normal) (y : Lower) :
    meetLower x y = x ↔ ∀ t, x.Has t → y.Has t := by
  constructor
  · intro e t yes
    exact ((has_meet x y t).mp (e.symm ▸ yes : (meetLower x y).Has t)).2
  · intro sub
    exact Lower.equal (normal_meet _ _) h fun t =>
      (has_meet _ _ _).trans ⟨And.left, fun a => ⟨a,sub t a⟩⟩

def score (x : Lower) := Bits.score x.scalars + x.unit.toNat + x.range.toNat

private theorem flag (a b : Bool) :
    (a && b).toNat ≤ a.toNat ∧ ((a && b).toNat = a.toNat → (a && b) = a) := by
  cases a <;> cases b <;> decide

theorem score_limit (x : Lower) : score x ≤ 11 := by
  have h := Bits.full x.scalars
  unfold score
  cases x.unit <;> cases x.range <;> simp [Bool.toNat] <;> omega

theorem score_known {x : Lower} (bits : x.scalars.toNat < 32) (ok : x.Normal) :
    score x ≤ 7 := by
  have h := Bits.known _ bits ok
  unfold score
  cases x.unit <;> cases x.range <;> simp [Bool.toNat] <;> omega

theorem loss (x y : Lower) (diff : meetLower x y ≠ x) : score (meetLower x y) < score x := by
  obtain ⟨a,u⟩ := flag x.unit y.unit
  obtain ⟨b,r⟩ := flag x.range y.range
  change Bits.score (Bits.inter x.scalars y.scalars) +
    (x.unit && y.unit).toNat + (x.range && y.range).toNat < _
  unfold score
  by_cases e : Bits.inter x.scalars y.scalars = x.scalars
  · rw [e]
    apply Classical.byContradiction
    intro wrong
    apply diff
    have h := u (by omega)
    have k := r (by omega)
    change Lower.mk (Bits.inter x.scalars y.scalars) (x.unit && y.unit) (x.range && y.range) = x
    rw [e, h, k]
  · have := Bits.score_lt _ _ e
    omega

/-- Uncompressed demands, including repeated uses at the same port. -/
def combine (ds : List Lower) : Cap := ds.foldl (fun u x => meet u (some x)) none

theorem allows_combine (ds : List Lower) (t : Option Lower.Tag) :
    Allows (combine ds) t ↔ ∀ x ∈ ds, Allows (some x) t := by
  suffices ∀ c : Cap, Allows (ds.foldl (fun u x => meet u (some x)) c) t ↔
      Allows c t ∧ ∀ x ∈ ds, Allows (some x) t by
    simpa only [combine,show Allows none t from trivial, true_and] using this none
  induction ds with
  | nil => simp
  | cons x ds ih => intro c; simp only [List.foldl_cons, ih, allows_meet, List.forall_mem_cons, and_assoc]

end Yulang.UnifiedInference.SccProjection.Upper
