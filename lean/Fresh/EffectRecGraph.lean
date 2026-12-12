import Fresh.EffectOpenSubst
import Fresh.Horn

/-! Positive row constraints over finite values. A head holds either
    a terminal payload or a tag and the state for its entire suffix.
    The state and the structural payload are independent parameters. -/
namespace Fresh.Effect.Branch.Regular

inductive Head (N A : Type) where
  | atom (a : A)
  | bit (b : Bool)
  | edge (t : String) (to : N)
  deriving DecidableEq

inductive Select where
  | all
  | except (t : String)
  | bit (b : Bool) (keep : Bool)
  deriving DecidableEq

inductive Rule (N A : Type) where
  | emit (dst : N) (h : Head N A)
  | flow (dst src : N) (sel : Select)
  | pop (dst : N) (t : String) (src : N)
  | visible (dst src pending : N)
  deriving DecidableEq

abbrev Rows (N A : Type) := N → Data A → Prop
abbrev System (N A : Type) := List (Rule N A)
abbrev Table (N A : Type) := List (N × Head N A)
variable {N A : Type}

def label : Data A → Option String
  | .tag t _ => some t
  | _ => none

def flag : Data A → Option Bool
  | .bit b => some b
  | _ => none

def Select.test (name : Option String) (b : Option Bool) : Select → Bool
  | .all => true
  | .except t => decide (name ≠ some t)
  | .bit c keep => decide (b = some c) == keep

def Head.name : Head N A → Option String
  | .edge t _ => some t
  | _ => none

def Head.bool : Head N A → Option Bool
  | .bit b => some b
  | _ => none

inductive Den (s : Rows N A) : Head N A → Data A → Prop where
  | atom (a) : Den s (.atom a) (.int a)
  | bit (b) : Den s (.bit b) (.bit b)
  | edge {i x} (t) : s i x → Den s (.edge t i) (.tag t x)

theorem Den.name {s : Rows N A} {h x} (m : Den s h x) : label x = h.name := by
  cases m <;> rfl

theorem Den.bool {s : Rows N A} {h x} (m : Den s h x) : flag x = h.bool := by
  cases m <;> rfl

def Rule.Holds (s : Rows N A) : Rule N A → Prop
  | .emit i h => ∀ x, Den s h x → s i x
  | .flow i j f => ∀ x, s j x → f.test (label x) (flag x) = true → s i x
  | .pop i t j => ∀ x, s j (.tag t x) → s i x
  | .visible i j k => ∀ x y, s j x → s k y → label y = label x → s i x

def Model (rs : System N A) (s : Rows N A) := ∀ r ∈ rs, r.Holds s

/-- An infinite cycle on its own cannot supply a finite value. -/
inductive Path (g : Table N A) : N → Data A → Prop where
  | atom {i a} : (i,.atom a) ∈ g → Path g i (.int a)
  | bit {i b} : (i,.bit b) ∈ g → Path g i (.bit b)
  | edge {i t j x} : (i,.edge t j) ∈ g → Path g j x → Path g i (.tag t x)

theorem path_iff {g : Table N A} {i x} :
    Path g i x ↔ ∃ h, (i,h) ∈ g ∧ Den (Path g) h x := by
  constructor
  · intro a
    cases a with
    | atom m => exact ⟨_,m,.atom _⟩
    | bit m => exact ⟨_,m,.bit _⟩
    | edge m p => exact ⟨_,m,.edge _ p⟩
  · rintro ⟨_,m,h⟩
    cases h with
    | atom => exact .atom m
    | bit => exact .bit m
    | edge _ p => exact .edge m p

end Fresh.Effect.Branch.Regular
