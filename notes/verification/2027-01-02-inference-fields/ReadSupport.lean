import Std

/-!
Model a decision before a group of reads. The constructor classes are
fixed by the already known equations. Extra scalar edges may be enabled
in either direction by defaults. The model must cover all other ways to
obtain a bound. These premises concern a successful decision only.
-/
namespace Yuami.ReadSupport

variable {P C : Type}

inductive Evidence (colour : P → C) (bound : P → Prop)
    (extra : P → P → Prop) : P → Prop where
  | seed {x} : bound x → Evidence colour bound extra x
  | same {x y} : Evidence colour bound extra x → colour x = colour y →
      Evidence colour bound extra y
  | transfer {x y} : Evidence colour bound extra x → (extra x y ∨ extra y x) →
      Evidence colour bound extra y

def marked (bound : P → Prop) (link : P → P → Prop) (x : P) : Prop :=
  bound x ∨ ∃ y, link x y ∨ link y x

/-- It suffices to mark both endpoint classes before learning which
default edges are active. Their transitive closure need not be built. -/
theorem untouched (colour : P → C) (bound : P → Prop)
    (possible active : P → P → Prop) (subset : ∀ x y, active x y → possible x y)
    (x : P) (clear : ∀ y, colour y = colour x → ¬marked bound possible y) :
    ¬Evidence colour bound active x := by
  intro h
  induction h with
  | seed e => exact clear _ rfl (.inl e)
  | same _ eq ih => exact ih (fun y hy => clear y (hy.trans eq))
  | transfer _ edge _ =>
    apply clear _ rfl
    exact .inr ⟨_, edge.symm.imp (subset _ _) (subset _ _)⟩

/-- Connecting reads in order is identical if the only lookup result
is the ordinary record demand. A mixed wave is outside this premise. -/
theorem all_record {S R : Type} (resolve direct : S → R → S) (reads : List R)
    (same : ∀ r ∈ reads, ∀ s, resolve s r = direct s r) (s : S) :
    reads.foldl resolve s = reads.foldl direct s := by
  induction reads generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, same r (by simp) s]
    exact ih (fun q h => same q (by simp [h])) _

#print axioms untouched
#print axioms all_record
end Yuami.ReadSupport
