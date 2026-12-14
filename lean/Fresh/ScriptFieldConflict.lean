import Fresh.EffectMethodSelect

/-! §5.8a. A field which exists on only some alternatives competes
    with a visible effect method. Use the same signed visibility test
    as ordinary selection; sibling paths do not grant permission. -/
namespace Fresh.Effect.Dot
open Yulang.Methods
variable {n : Nat} {α : Type}

/-- The value tier and role tier have no common solution. Check the
    field tier on each known alternative before selecting an effect. -/
def conflict (s : Site) (hasField : α → Bool) (xs : List α)
    (x : Groups n) (z : Place n) : Bool :=
  xs.any hasField && xs.any (fun a => !(hasField a)) &&
    (parents x z).any (fun p => (s.methods p s.name).isSome)

theorem conflict_exact (s : Site) (hasField : α → Bool) (xs : List α)
    (x : Groups n) (z : Place n) :
    conflict s hasField xs x z = true ↔
      (∃ a ∈ xs, hasField a = true) ∧ (∃ b ∈ xs, hasField b = false) ∧
      ∃ p op d, x.Has (origin z.zone ⟨p,op⟩) ∧ s.methods p s.name = some d := by
  simp only [conflict, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
    Option.isSome_iff_exists, parents_exact, and_assoc]
  constructor
  · rintro ⟨a,b,p,⟨op,hit⟩,d,found⟩
    exact ⟨a,b,p,op,d,hit,found⟩
  · rintro ⟨a,b,p,op,d,hit,found⟩
    exact ⟨a,b,p,⟨op,hit⟩,d,found⟩

theorem conflict_ambiguous (s : Site) (hasField : α → Bool) (xs : List α)
    (x : Groups n) (z : Place n)
    (direct : s.receiver.getD [] = [])
    (roles : Yulang.MethodResolution.NoRole s.roles s.name)
    (hit : conflict s hasField xs x z = true) :
    select (Target.direct .field :: s.choices (parents x z)) = .ambiguous := by
  obtain ⟨_,_,p,op,d,visible,found⟩ := (conflict_exact ..).mp hit
  apply (select_ambiguous_iff _).mpr
  refine ⟨_, .head _, .effect p d, .tail _ ?_, by simp⟩
  exact (s.choices_exact ..).mpr
    ⟨direct, roles, (parents_exact ..).mpr ⟨op,visible⟩, found⟩

end Fresh.Effect.Dot
