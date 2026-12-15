import Yulang.StructuralBase

/-!
Directed obligations in record_literal_method_receiver_error.yu and
my_private_method_selection_deferred.yu after method selection. Forget
nominal identity but keep the record representation. No explicit cast
or inserted conversion is modeled here.
-/

namespace Yulang.StructuralBase

variable {Row : Type u} {leRow : Row → Row → Prop}

/-- Observe the outer arrow or record shape. For a record we can also
witness the absence of one label. Width subtyping preserves absence. -/
inductive Observation where
  | function
  | record
  | missing (label : Nat)

def observes (o : Observation) : Ty Row → Prop
  | .top => True
  | .union a b => observes o a ∨ observes o b
  | .inter a b => observes o a ∧ observes o b
  | .arrow .. => o = .function
  | .emptyRecord => o = .record ∨ ∃ k, o = .missing k
  | t@(.record ..) => o = .record ∨ ∃ k, o = .missing k ∧ t.lookup k = none
  | _ => False

theorem observes_record {t : Ty Row} (r : IsRecord t) (o : Observation) :
    observes o t ↔ o = .record ∨ ∃ k, o = .missing k ∧ t.lookup k = none := by
  cases r <;> simp [observes, Ty.lookup]

theorem observes_mono {a b : Ty Row} (h : Subtype leRow a b) (o : Observation) :
    observes o a → observes o b := by
  induction h with
  | refl => exact id
  | trans _ _ ab bc => exact fun h => bc (ab h)
  | bottom => exact False.elim
  | top => exact fun _ => trivial
  | unionLeft => exact Or.inl
  | unionRight => exact Or.inr
  | unionElim _ _ ac bc => exact fun h => h.elim ac bc
  | interLeft => exact fun h => h.1
  | interRight => exact fun h => h.2
  | interIntro _ _ ca cb => exact fun h => ⟨ca h, cb h⟩
  | pair | variant => exact False.elim
  | arrow => exact id
  | @record source target rs rt fields _ _ =>
    rw [observes_record rs, observes_record rt]
    rintro (h | ⟨k, h, absent⟩)
    · exact .inl h
    · refine .inr ⟨k, h, ?_⟩
      cases found : target.lookup k with
      | none => rfl
      | some v =>
        obtain ⟨_, present⟩ := fields k v found
        simp [absent] at present

theorem missing_projection {source target : Ty Row} (rs : IsRecord source)
    (rt : IsRecord target) {k : Nat} (absent : source.lookup k = none)
    {v} (present : target.lookup k = some v) : ¬ Subtype leRow source target := by
  intro sub
  have lost := observes_mono sub (.missing k)
    ((observes_record rs _).mpr (.inr ⟨k, rfl, absent⟩))
  simp [observes_record rt, present] at lost

/-- These two rejections hold independently, even with arbitrary intermediate
unions, intersections and transitivity in the two subtype derivations. -/
theorem constructor_application_conflicts {output payload : Ty Row}
    (ro : IsRecord output) (rp : IsRecord payload)
    (a b c d : Ty Row) (s t u v : Row) :
    (¬ Subtype leRow output (.arrow a s b t)) ∧
    (¬ Subtype leRow (.arrow c u d v) payload) := by
  constructor
  · intro sub
    have bad := observes_mono sub .record ((observes_record ro _).mpr (.inl rfl))
    simp [observes] at bad
  · intro sub
    have bad := observes_mono sub .function rfl
    simp [observes_record rp] at bad

end Yulang.StructuralBase
