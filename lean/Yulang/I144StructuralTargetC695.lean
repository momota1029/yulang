import Yulang.I144PendingWitnessC695

/-! Constructor-aligned discharge. The restriction is on the compared
target, not on an input recognizer. Arbitrary unions of whole frames are
intentionally not targets of this rule. -/
namespace Yulang.I144.C695.StructuralTarget

def Rel (p : Bool) (a b : Common.Ty) : Prop :=
  if p then Common.Subtype a b else Common.Subtype b a

theorem rel_refl (p : Bool) (a : Common.Ty) : Rel p a a := by
  cases p <;> exact Common.subtype_refl _

theorem rel_trans {p : Bool} {a b c : Common.Ty} (h : Rel p a b) (j : Rel p b c) :
    Rel p a c := by
  cases p
  · exact Common.subtype_trans j h
  · exact Common.subtype_trans h j

theorem rel_pair (p : Bool) (a b c d : Common.Ty) :
    Rel p (Common.pair a b) (Common.pair c d) ↔ Rel p a c ∧ Rel p b d := by
  cases p
  · exact Common.common_pair_iff c d a b
  · exact Common.common_pair_iff a b c d

theorem rel_variant (p : Bool) (tag : Nat) (a b : Common.Ty) :
    Rel p (Common.variant tag a) (Common.variant tag b) ↔ Rel p a b := by
  cases p
  · exact Common.common_variant_iff tag b a
  · exact Common.common_variant_iff tag a b

theorem rel_arrow (p : Bool) (a b c d : Common.Ty) (incoming outgoing : Common.Row) :
    Rel p (Common.arrow a incoming b outgoing) (Common.arrow c incoming d outgoing) ↔
      Rel (!p) a c ∧ Rel p b d := by
  cases p
  · change Common.Subtype (Common.arrow c incoming d outgoing) (Common.arrow a incoming b outgoing) ↔
      Common.Subtype a c ∧ Common.Subtype d b
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).trans
      ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h => ⟨h.1,Common.rowLe_refl _,h.2,Common.rowLe_refl _⟩⟩
  · change Common.Subtype (Common.arrow a incoming b outgoing) (Common.arrow c incoming d outgoing) ↔
      Common.Subtype c a ∧ Common.Subtype b d
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).trans
      ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h => ⟨h.1,Common.rowLe_refl _,h.2,Common.rowLe_refl _⟩⟩

structure Axis (α : Type) (p : Bool) where
  value : α → Common.Ty
  peak : α
  extreme : ∀ x, Rel p (value x) (value peak)

inductive Tree (α : Type) : Bool → Type where
  | leaf (axis : Axis α p) : Tree α p
  | pair (left right : Tree α p) : Tree α p
  | variant (tag : Nat) (body : Tree α p) : Tree α p
  | arrow (arg : Tree α (!p)) (ret : Tree α p) (argRow retRow : Common.Row) : Tree α p

def Tree.Target : Tree α p → Type
  | .leaf _ => Common.Ty
  | .pair a b => a.Target × b.Target
  | .variant _ a => a.Target
  | .arrow a b _ _ => a.Target × b.Target

def Tree.denote : (t : Tree α p) → t.Target → Common.Ty
  | .leaf _, x => x
  | .pair a b, (x,y) => Common.pair (a.denote x) (b.denote y)
  | .variant tag a, x => Common.variant tag (a.denote x)
  | .arrow a b r s, (x,y) => Common.arrow (a.denote x) r (b.denote y) s

def Tree.read : Tree α p → α → Common.Ty
  | .leaf a, x => a.value x
  | .pair a b, x => Common.pair (a.read x) (b.read x)
  | .variant tag a, x => Common.variant tag (a.read x)
  | .arrow a b r s, x => Common.arrow (a.read x) r (b.read x) s

def Tree.envelope : Tree α p → Common.Ty
  | .leaf a => a.value a.peak
  | .pair a b => Common.pair a.envelope b.envelope
  | .variant tag a => Common.variant tag a.envelope
  | .arrow a b r s => Common.arrow a.envelope r b.envelope s

def Tree.samples : Tree α p → List α
  | .leaf a => [a.peak]
  | .pair a b | .arrow a b _ _ => a.samples ++ b.samples
  | .variant _ a => a.samples

theorem Tree.read_below_envelope (t : Tree α p) (x : α) :
    Rel p (t.read x) t.envelope := by
  induction t with
  | leaf a => exact a.extreme x
  | pair a b ha hb => exact (rel_pair _ _ _ _ _).mpr ⟨ha,hb⟩
  | variant tag a h => exact (rel_variant _ _ _ _).mpr h
  | arrow a b r s ha hb => exact (rel_arrow _ _ _ _ _ _ _).mpr ⟨ha,hb⟩

theorem Tree.samples_imply_envelope (t : Tree α p) (target : t.Target)
    (all : ∀ x ∈ t.samples, Rel p (t.read x) (t.denote target)) :
    Rel p t.envelope (t.denote target) := by
  induction t with
  | leaf a => exact all a.peak (List.mem_singleton_self _)
  | pair a b ha hb =>
    rcases target with ⟨u,v⟩
    apply (rel_pair _ _ _ _ _).mpr
    exact ⟨ha u fun x hit => ((rel_pair _ _ _ _ _).mp
      (all x (List.mem_append_left _ hit))).1,
      hb v fun x hit => ((rel_pair _ _ _ _ _).mp
      (all x (List.mem_append_right _ hit))).2⟩
  | variant tag a ih =>
    exact (rel_variant _ _ _ _).mpr (ih target fun x hit =>
      (rel_variant _ _ _ _).mp (all x hit))
  | arrow a b r s ha hb =>
    rcases target with ⟨u,v⟩
    apply (rel_arrow _ _ _ _ _ _ _).mpr
    exact ⟨ha u fun x hit => ((rel_arrow _ _ _ _ _ _ _).mp
      (all x (List.mem_append_left _ hit))).1,
      hb v fun x hit => ((rel_arrow _ _ _ _ _ _ _).mp
      (all x (List.mem_append_right _ hit))).2⟩

theorem Tree.exact_samples (t : Tree α p) (target : t.Target) :
    (∀ x ∈ t.samples, Rel p (t.read x) (t.denote target)) ↔
      ∀ x, Rel p (t.read x) (t.denote target) :=
  ⟨fun h x => rel_trans (t.read_below_envelope x) (t.samples_imply_envelope target h),
   fun h x _ => h x⟩

theorem Tree.exact_envelope (t : Tree α p) (target : t.Target) :
    Rel p t.envelope (t.denote target) ↔ ∀ x, Rel p (t.read x) (t.denote target) :=
  ⟨fun h x => rel_trans (t.read_below_envelope x) h,
   fun h => t.samples_imply_envelope target fun x _ => h x⟩

end Yulang.I144.C695.StructuralTarget
