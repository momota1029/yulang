import Fresh.EffectPropagation

/-! T3 reads only concrete visible parents at the block's least solution.
    The resulting schemes still carry the original symbolic rows. -/
namespace Fresh.Effect.Block

def allowed (ann : Option (List Nat)) : Head → Bool
  | .known p => match ann with
    | none => true
    | some ps => decide (p ∈ ps)
  | .tail _ => true

def read (facts : List Fact) (name : Nat) : List Head :=
  (facts.filter fun f => f.1 == name).map Prod.snd

theorem read_exact (facts : List Fact) (name h) :
    h ∈ read facts name ↔ (name,h) ∈ facts := by
  simp [read]

def validate (ds : List Member) :=
  let facts := snapshot ds
  ds.all fun d => (read facts d.name).all (allowed d.annotation)

def Valid (ds : List Member) :=
  ∀ d ∈ ds, ∀ h, Forced ds (d.name,h) → allowed d.annotation h = true

theorem validate_exact (ds : List Member) : validate ds = true ↔ Valid ds := by
  simp only [validate,List.all_eq_true,read_exact,snapshot_exact,Valid]

theorem order_independent {ds es : List Member} (eq : ∀ d, d ∈ ds ↔ d ∈ es) :
    validate ds = validate es := by
  apply Bool.eq_iff_iff.mpr
  simp only [validate_exact,Valid,eq,forced_congr eq]

def specialize (facts : List Fact) (name : Nat) (θ : Nat → List Nat) : List Nat :=
  (read facts name).flatMap fun h => match h with
    | .known p => [p]
    | .tail s => θ s

theorem specialize_exact (ds : List Member) (i θ p) :
    p ∈ specialize (snapshot ds) i θ ↔
      Forced ds (i,.known p) ∨ ∃ s, Forced ds (i,.tail s) ∧ p ∈ θ s := by
  simp only [specialize,List.mem_flatMap,read_exact,snapshot_exact]
  constructor
  · rintro ⟨h,m,v⟩
    cases h with
    | known q =>
      obtain rfl := List.mem_singleton.mp v
      exact .inl m
    | tail s => exact .inr ⟨s,m,v⟩
  · rintro (m | ⟨s,m,h⟩)
    · exact ⟨_,m,List.mem_singleton_self _⟩
    · exact ⟨_,m,h⟩

/-- The snapshot, never its later specialization, determines acceptance. -/
def instantiate (ds : List Member) (i : Nat) (θ : Nat → List Nat) :=
  if validate ds then some (specialize (snapshot ds) i θ) else none

theorem instantiate_exact (ds : List Member) (i θ) :
    (instantiate ds i θ).isSome = true ↔ Valid ds := by
  rw [← validate_exact,instantiate]
  cases validate ds <;> simp

theorem later_tail {ds : List Member} (ok : Valid ds) {d : Member} (m : d ∈ ds)
    {θ p} (outside : allowed d.annotation (.known p) = false)
    (visible : p ∈ specialize (snapshot ds) d.name θ) :
    ∃ s, Forced ds (d.name,.tail s) ∧ p ∈ θ s := by
  rcases (specialize_exact ..).mp visible with now | late
  · have h := ok d m _ now
    rw [outside] at h; contradiction
  · exact late

end Fresh.Effect.Block
