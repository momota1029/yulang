import Yulang.I144FiniteArmPacketC694

namespace Yulang.I144.C694.ProductCover
open Common (Ty Subtype Equivalent)
open TwoEndpoints (pair_union_factor)

def join : List Ty → Ty
  | [] => .bottom
  | a :: as => .union a (join as)

theorem join_below (xs : List Ty) (t : Ty) :
    Subtype (join xs) t ↔ ∀ x ∈ xs, Subtype x t := by
  induction xs with
  | nil => simp only [join,List.not_mem_nil,false_implies,implies_true,iff_true]
           exact CommonEffectTypeNormalisation.bottom_subtype _
  | cons h xs ih =>
    rw [join,Common.common_union_is_join,ih]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨head,tail⟩ x (rfl|mem)
      · exact head
      · exact tail x mem
    · intro all
      exact ⟨all _ (.inl rfl),fun x h => all x (.inr h)⟩

theorem member_below_join (xs : List Ty) (x : Ty) (mem : x ∈ xs) : Subtype x (join xs) :=
  (join_below xs _).mp (Common.subtype_refl _) x mem

theorem join_subset (xs ys : List Ty) (h : ∀ x ∈ xs, x ∈ ys) :
    Subtype (join xs) (join ys) :=
  (join_below xs _).mpr fun x mem => member_below_join ys x (h x mem)

theorem join_one (x : Ty) : Equivalent (join [x]) x :=
  ⟨(join_below [x] x).mpr (by intro y mem; obtain rfl := List.mem_singleton.mp mem; exact Common.subtype_refl _),
   member_below_join [x] x (by simp)⟩

theorem pair_preserves_equiv {a a' b b' : Ty} (h : Equivalent a a') (j : Equivalent b b') :
    Equivalent (Common.pair a b) (Common.pair a' b') :=
  ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨h.1,j.1⟩,(Common.common_pair_iff _ _ _ _).mpr ⟨h.2,j.2⟩⟩

theorem join_pair (xs : List α) (p q : α → Ty) (h : xs ≠ []) :
    Equivalent (join (xs.map (fun x => Common.pair (p x) (q x))))
      (Common.pair (join (xs.map p)) (join (xs.map q))) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact Common.equivalent_trans (join_one _) (pair_preserves_equiv
        (Common.equivalent_symm (join_one _)) (Common.equivalent_symm (join_one _)))
    | cons y ys =>
      have subs := ih (by simp)
      let left := join ((y::ys).map p)
      let right := join ((y::ys).map q)
      have bridge : Equivalent
        (.union (Common.pair (p x) (q x)) (join ((y::ys).map (fun t => Common.pair (p t) (q t)))))
        (.union (Common.pair (p x) (q x)) (Common.pair left right)) :=
        ⟨Common.common_union_mono (Common.subtype_refl _) subs.1,
         Common.common_union_mono (Common.subtype_refl _) subs.2⟩
      exact Common.equivalent_trans bridge (pair_union_factor (p x) (q x) left right)

inductive Tree (α : Type) where
  | leaf (value : α → Ty) (whereMax : α) (bound : ∀ a, Subtype (value a) (value whereMax))
  | pair (left right : Tree α)

def Tree.read (a : α) : Tree α → Ty
  | .leaf f _ _ => f a
  | .pair p q => Common.pair (p.read a) (q.read a)

def Tree.peak : Tree α → Ty
  | .leaf f a _ => f a
  | .pair p q => Common.pair p.peak q.peak

def Tree.samples : Tree α → List α
  | .leaf _ a _ => [a]
  | .pair p q => p.samples ++ q.samples

theorem Tree.samples_nonempty (t : Tree α) : t.samples ≠ [] := by
  induction t with
  | leaf f a b => simp [Tree.samples]
  | pair a b ha hb => simp [Tree.samples,ha]

theorem Tree.below_peak (t : Tree α) (a : α) : Subtype (t.read a) t.peak := by
  induction t with
  | leaf f atMax h => exact h a
  | pair p q hp hq => exact (Common.common_pair_iff _ _ _ _).mpr ⟨hp,hq⟩

theorem Tree.peak_below_samples (t : Tree α) :
    Subtype t.peak (join (t.samples.map t.read)) := by
  induction t with
  | leaf f a b => exact member_below_join [f a] (f a) (by simp)
  | pair p q hp hq =>
    have subL : Subtype (join (p.samples.map p.read)) (join ((p.samples ++ q.samples).map p.read)) :=
      join_subset _ _ (by simp [List.mem_map]; intro x h; exact .inl ⟨x,h,rfl⟩)
    have subR : Subtype (join (q.samples.map q.read)) (join ((p.samples ++ q.samples).map q.read)) :=
      join_subset _ _ (by simp [List.mem_map]; intro x h; exact .inr ⟨x,h,rfl⟩)
    have both := (Common.common_pair_iff p.peak q.peak _ _).mpr
      ⟨Common.subtype_trans hp subL,Common.subtype_trans hq subR⟩
    have fact := (join_pair (p.samples ++ q.samples) p.read q.read (Tree.samples_nonempty (.pair p q))).2
    exact Common.subtype_trans both fact

theorem Tree.finite_cover (t : Tree α) (target : Ty) :
    (∀ x ∈ t.samples, Subtype (t.read x) target) ↔ ∀ a, Subtype (t.read a) target := by
  constructor
  · intro sampled a
    have joined : Subtype (join (t.samples.map t.read)) target := (join_below _ _).mpr (by
      intro y mem
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
      exact sampled x h)
    exact Common.subtype_trans (t.below_peak a) (Common.subtype_trans t.peak_below_samples joined)
  · intro all a _; exact all a

end Yulang.I144.C694.ProductCover
