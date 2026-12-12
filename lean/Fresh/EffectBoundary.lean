import Fresh.EffectChecked

/-! Check or insert the ordinary adapter on either side of a boundary.
    Both the answer of the checker and the resulting computation agree. -/
namespace Fresh.Effect
variable {n : Nat} (p q : Zone n)

def relocate (r : Row n) : Row n := fun o => r (move q p o)

def moved (xs : Events n) : Events n := xs.map (move p q)

theorem moved_exact (xs : Events n) (o) :
    o ∈ moved p q xs ↔ relocate p q (denotes xs) o := by
  rw [moved,List.mem_map]
  constructor
  · rintro ⟨x,m,rfl⟩
    simpa only [relocate,denotes,roundtrip]
  · exact fun m => ⟨_,m,roundtrip _ _ _⟩

theorem included_moved (xs ys : Events n) :
    included (moved p q xs) (moved p q ys) = included xs ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [included_exact,Below,denotes,moved_exact,relocate]
  constructor
  · intro h o m
    specialize h (move p q o)
    rw [roundtrip] at h
    exact h m
  · exact fun h _ => h _

def Demand.across (d : Demand n) : Demand n :=
  ⟨moved p q d.incoming,moved p q d.outgoing⟩

def Offer.across (s : Offer n) : Offer n :=
  ⟨s.input.map (moved p q),moved p q s.body⟩

theorem check_across (s : Offer n) (d : Demand n) :
    (s.across p q).check (d.across p q) = s.check d := by
  unfold Offer.across Offer.check Demand.across
  cases s.input <;> simp only [Option.map_none,Option.map_some,Option.getD_none,
    Option.getD_some,included_moved]

theorem insert_across (body : Events n) (d : Demand n) (a b : Shape) (f : Val n (.plain a b)) :
    (Offer.mk none (moved p q body)).insert (P := Val n a) (Q := Val n b)
        (d.across p q) (carry p q (.plain a b) f) =
      ((Offer.mk none body).insert (P := Val n a) (Q := Val n b) d f).map
        (carry p q (.handler a b)) := by
  have h : (Offer.mk none (moved p q body)).check (d.across p q) =
      (Offer.mk none body).check d := check_across p q ⟨none,body⟩ d
  unfold Offer.insert
  rw [h]
  split
  · exact congrArg some (force_cross p q a b f).symm
  · rfl

theorem Trace.Fits.cross_iff (s : Shape) (t : Run n s) (r : Row n) (P : Val n s → Prop) :
    (cross p q s t).Fits (relocate p q r) (fun y => P (carry q p s y)) ↔ t.Fits r P := by
  induction t with
  | ret x => simp only [cross,map,Fits,carry_back]
  | ask o v k ih => simp only [cross,map,Fits,relocate,roundtrip] at ih ⊢; simp only [ih]

/-- A local action and the body of an imported closure can use the
    very same key. Only the latter crosses the lexical boundary. -/
theorem imported_bound (a b : Shape) (f : Val n (.plain a b))
    {body incoming : Row n} {A : Val n a → Prop} {B : Val n b → Prop}
    (ok : Strict _ _ A B body f) :
    Handles (fun x => A (carry q p a x)) (fun y => B (carry q p b y))
      ⟨incoming,join (relocate p q body) incoming⟩
      (carry p q (.handler a b) (force f)) := by
  rw [force_cross]
  apply force_valid
  intro x h
  exact (Trace.Fits.cross_iff p q b _ _ _).mpr (ok _ h)

end Fresh.Effect
