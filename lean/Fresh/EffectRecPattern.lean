import Fresh.EffectRecBounds

/-! Lower ordered pattern operations to the recursive row solver.
    A right alternative sees only values missed by the left one. -/
namespace Fresh.Effect.Branch.Regular.Form
variable {A : Type}

def miss (d : Form A) : Pat → Form A
  | .bind => .zero
  | .bit b => .filter (.bit b false) d
  | .tag t p => .plus (.filter (.except t) d) (.tagged t ((d.strip t).miss p))
  | .either l r => (d.miss l).miss r

def bind (d : Form A) : Pat → Form A
  | .bind => d
  | .bit b => .filter (.bit b true) d
  | .tag t p => (d.strip t).bind p
  | .either l r => .plus (d.bind l) ((d.miss l).bind r)

theorem miss_exact (s : Env A) (p d x) :
    (miss d p).read s x ↔ d.read s x ∧ p.pick x = none := by
  induction p generalizing d x with
  | bind => simp [miss,read,Pat.pick]
  | bit b =>
    cases x with
    | bit c => by_cases e : b = c <;> simp [miss,read,Pat.pick,Select.test,flag,e,eq_comm]
    | _ => simp [miss,read,Pat.pick,Select.test,flag]
  | tag t p ih =>
    simp only [miss,read,ih,Select.test,decide_eq_true_eq]
    cases x with
    | tag u x =>
      by_cases e : t = u
      · subst t; simp [label,Pat.pick]
      · simp [label,Pat.pick,e,Ne.symm e]
    | _ => simp [label,Pat.pick]
  | either l r a b =>
    rw [miss,b,a,Pat.pick]
    cases l.pick x <;> simp

theorem bind_exact (s : Env A) (p d y) :
    (bind d p).read s y ↔ ∃ x, d.read s x ∧ p.pick x = some y := by
  induction p generalizing d y with
  | bind => simp [bind,Pat.pick]
  | bit b =>
    rw [bind,read]
    constructor
    · rintro ⟨m,h⟩
      refine ⟨_,m,?_⟩
      cases y with
      | bit c =>
        have e : c = b := by simpa [Select.test,flag] using h
        simp [Pat.pick,e]
      | _ => contradiction
    · rintro ⟨x,m,h⟩
      cases x with
      | bit c =>
        by_cases e : b = c
        · subst b; simp [Pat.pick] at h; subst y; simp [m,Select.test,flag]
        · simp [Pat.pick,e] at h
      | _ => contradiction
  | tag t p ih =>
    rw [bind,ih]
    constructor
    · rintro ⟨x,m,h⟩
      exact ⟨.tag t x,m,by simp [Pat.pick,h]⟩
    · rintro ⟨x,m,h⟩
      cases x with
      | tag u z =>
        by_cases e : t = u
        · subst u; exact ⟨z,m,by simpa [Pat.pick] using h⟩
        · simp [Pat.pick,e] at h
      | _ => contradiction
  | either l r a b =>
    rw [bind,read,a,b]
    simp only [miss_exact,Pat.pick]
    constructor
    · rintro (⟨x,m,e⟩|⟨x,⟨m,h⟩,e⟩)
      · exact ⟨x,m,by rw [e]; rfl⟩
      · exact ⟨x,m,by rw [h]; exact e⟩
    · rintro ⟨x,m,h⟩
      cases eq : l.pick x with
      | some v => rw [eq] at h; exact .inl ⟨x,m,eq.trans h⟩
      | none => rw [eq] at h; exact .inr ⟨x,⟨m,eq⟩,h⟩

end Fresh.Effect.Branch.Regular.Form
