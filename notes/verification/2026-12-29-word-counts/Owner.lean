import Std

/-! A checked, unqualified occurrence in a library body has a local
    binding (if any) and an inherited binding. Encode the owner before
    sharing a constructor table with the caller. -/
namespace LibraryTags

variable {Module Family Label α : Type}
  [DecidableEq Module] [DecidableEq Family] [DecidableEq Label]

abbrev Key (M F L : Type) := Option M × F × L

def resolve (owner : Module) (localFamily inherited : Label → Option Family)
    (name : Label) : Option (Key Module Family Label) :=
  match localFamily name with
  | some f => some (some owner, f, name)
  | none => (inherited name).map (none, ·, name)

def select (expected : Option (Key Module Family Label))
    (actual : Key Module Family Label) (hit miss : α) : α :=
  if expected = some actual then hit else miss

variable (owner : Module) (opened inherited : Label → Option Family) (x : Label)
  (f : Family) (hit miss : α)

theorem owned (h : opened x = some f) :
    select (resolve owner opened inherited x) (some owner, f, x) hit miss = hit := by
  simp [select, resolve, h]

theorem isolated (h : opened x = some f) (g : Family) (y : Label) :
    select (resolve owner opened inherited x) (none, g, y) hit miss = miss := by
  simp [select, resolve, h]

theorem separate (h : opened x = some f) (other : Module) (hne : owner ≠ other) :
    select (resolve owner opened inherited x) (some other, f, x) hit miss = miss := by
  simp [select, resolve, h, hne]

omit [DecidableEq Module] [DecidableEq Family] [DecidableEq Label] in
theorem fallback (h : opened x = none) :
    resolve owner opened inherited x = (inherited x).map (none, ·, x) := by
  simp [resolve, h]

#print axioms owned
#print axioms isolated
#print axioms separate
#print axioms fallback
end LibraryTags
