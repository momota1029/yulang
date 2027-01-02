/-! Local rewrites in the ordinary-child path. An action may produce a
    drawing and a box, or fail with its own diagnostic. -/
namespace Ordinary
variable {S B E : Type}
abbrev Action (S B E : Type) := S → Except E (S × B)

-- A padded element and an ordinary row always have different tags.
-- In particular a missing child must be diagnosed by the selected action.
theorem finish (highlight group token other missing : Action S B E)
    (pad row empty leaf : Bool) (disjoint : pad = true → row = false) :
    (if pad then highlight else if row then group else if empty then missing
     else if leaf then token else other) =
    (if empty && !row && !pad then missing else if row then group
     else if pad then highlight else if leaf then token else other) := by
  cases pad with
  | true => rw [disjoint rfl]; cases empty <;> rfl
  | false => cases empty <;> cases row <;> rfl

-- A script, operator or TeX letter cannot be an arrow, an enclosure,
-- a brace, a row or a text run. A note may also return the same class.
theorem classify {A : Type} (atom relation op fallback : A)
    (direct rel brace note : Bool)
    (disjoint : direct = true → rel = false ∧ brace = false) :
    (if rel then relation else if brace then op else if note then atom
     else if direct then atom else fallback) =
    (if direct then atom else if rel then relation else if brace then op
     else if note then atom else fallback) := by
  cases direct with
  | true =>
    obtain ⟨h, k⟩ := disjoint rfl
    rw [h, k]
    cases note <;> rfl
  | false => rfl

#print axioms finish
#print axioms classify
end Ordinary
