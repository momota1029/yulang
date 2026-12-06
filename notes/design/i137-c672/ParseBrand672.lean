namespace ParseBrand672

structure Key where
  brand : Nat
  green : Nat
  start : Nat
  deriving DecidableEq, Repr

structure Occurrence where
  path : List Nat
  key : Key
  width : Nat
  deriving DecidableEq, Repr

structure Row where
  path : List Nat
  brand : Nat
  green : Nat
  start : Nat
  width : Nat
  deriving DecidableEq, Repr

def Occurrence.encode (o : Occurrence) : Row :=
  ⟨o.path, o.key.brand, o.key.green, o.key.start, o.width⟩

def Row.decode (r : Row) : Occurrence :=
  ⟨r.path, ⟨r.brand, r.green, r.start⟩, r.width⟩

def owns (brand : Nat) (o : Occurrence) : Prop := o.key.brand = brand

def before (a b : Occurrence) : Prop := a.key.start + a.width ≤ b.key.start

def separated (a b : Occurrence) : Prop := before a b ∨ before b a

theorem model_codec (o : Occurrence) : o.encode.decode = o := by
  cases o with
  | mk _ key _ => cases key; rfl

theorem reconstructed_path (a b : Occurrence) (h : a.encode = b.encode) :
    a.path = b.path := congrArg Row.path h

theorem key_not_cross_brand (a b : Occurrence) (p q : Nat)
    (ha : owns p a) (hb : owns q b) (h : p ≠ q) : a.key ≠ b.key := by
  intro eq
  exact h (ha.symm.trans ((congrArg Key.brand eq).trans hb))

theorem same_brand_does_not_fix_path :
    ∃ a b : Occurrence, owns 11 a ∧ owns 11 b ∧ a.key = b.key ∧ a.path ≠ b.path := by
  exact ⟨⟨[0], ⟨11, 4, 3⟩, 0⟩, ⟨[1], ⟨11, 4, 3⟩, 0⟩,
    rfl, rfl, rfl, by decide⟩

theorem separated_nonempty_starts (a b : Occurrence)
    (pa : 0 < a.width) (pb : 0 < b.width) (h : separated a b) :
    a.key.start ≠ b.key.start := by
  intro e
  rcases h with h | h
  · unfold before at h
    omega
  · unfold before at h
    omega

theorem separated_nonempty_keys (a b : Occurrence)
    (pa : 0 < a.width) (pb : 0 < b.width) (h : separated a b) : a.key ≠ b.key := by
  intro eq
  exact separated_nonempty_starts a b pa pb h (congrArg Key.start eq)

def assemble (brand : Nat) (xs : List Occurrence) : Bool :=
  xs.all (fun o => o.key.brand == brand)

theorem assemble_iff (brand : Nat) (xs : List Occurrence) :
    assemble brand xs = true ↔ ∀ o ∈ xs, owns brand o := by
  simp [assemble, owns, List.all_eq_true]

theorem assemble_rejects_foreign (brand : Nat) (xs : List Occurrence)
    (o : Occurrence) (hm : o ∈ xs) (h : ¬ owns brand o) :
    assemble brand xs = false := by
  cases e : assemble brand xs with
  | false => rfl
  | true => exact False.elim (h ((assemble_iff brand xs).mp e o hm))

end ParseBrand672

#print axioms ParseBrand672.model_codec
#print axioms ParseBrand672.reconstructed_path
#print axioms ParseBrand672.key_not_cross_brand
#print axioms ParseBrand672.same_brand_does_not_fix_path
#print axioms ParseBrand672.separated_nonempty_starts
#print axioms ParseBrand672.separated_nonempty_keys
#print axioms ParseBrand672.assemble_iff
#print axioms ParseBrand672.assemble_rejects_foreign
