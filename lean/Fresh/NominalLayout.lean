import Fresh.EscapeBound

/-! Resolved declaration indices. Each constructor is nullary or has
    one positional parameter. The parameter number belongs to the
    declaration, not to the constructor or spelling of the pattern. -/
namespace Fresh.Effect.Branch.Nominal

structure Decl where
  owner : Nat
  arity : Nat
  layout : List (Option Nat)

structure Key where
  owner : Nat
  tag : Nat
  deriving DecidableEq, Repr

def Decl.Valid (d : Decl) :=
  ∀ i, some i ∈ d.layout → i < d.arity

def Decl.valid (d : Decl) := d.layout.all fun
  | none => true
  | some i => decide (i < d.arity)

theorem Decl.valid_exact (d : Decl) : d.valid = true ↔ d.Valid := by
  rw [valid,List.all_eq_true]
  constructor
  · intro h i m; exact of_decide_eq_true (h _ m)
  · rintro h (_|i) m
    · rfl
    · exact decide_eq_true (h i m)

def Decl.field (d : Decl) (k : Key) : Option (Option Nat) :=
  if d.owner = k.owner then d.layout[k.tag]? else none

theorem Decl.field_exact (d : Decl) (k v) :
    d.field k = some v ↔ d.owner = k.owner ∧ d.layout[k.tag]? = some v := by
  simp [field]

structure Arm (α : Type) where
  key : Key
  body : α

variable {α : Type}

def select (rs : List (Arm α)) (k : Key) := rs.find? fun a => decide (a.key = k)

def Covers (d : Decl) (rs : List (Arm α)) :=
  ∀ k v, d.field k = some v → ∃ r ∈ rs, r.key = k

def covers (d : Decl) (rs : List (Arm α)) :=
  (List.range d.layout.length).all fun i => (select rs ⟨d.owner,i⟩).isSome

theorem selected (rs : List (Arm α)) (k) :
    (select rs k).isSome = true ↔ ∃ r ∈ rs, r.key = k := by
  simp [select,List.find?_isSome]

theorem covers_exact (d : Decl) (rs : List (Arm α)) :
    covers d rs = true ↔ Covers d rs := by
  simp only [covers,List.all_eq_true,List.mem_range,selected]
  constructor
  · rintro ok ⟨o,i⟩ v h
    obtain ⟨rfl,hit⟩ := (d.field_exact ..).mp h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    exact ok i lt
  · intro ok i lt
    exact ok ⟨d.owner,i⟩ d.layout[i] ((d.field_exact ..).mpr ⟨rfl,List.getElem?_eq_getElem lt⟩)

theorem Covers.lookup {d : Decl} {rs : List (Arm α)} (ok : Covers d rs)
    {k v} (h : d.field k = some v) :
    ∃ a ∈ rs, select rs k = some a ∧ a.key = k := by
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp ((selected ..).mpr (ok k v h))
  exact ⟨a,List.mem_of_find?_eq_some e,e,of_decide_eq_true
    (List.find?_some (p := fun a : Arm α => decide (a.key = k)) e)⟩

end Fresh.Effect.Branch.Nominal
