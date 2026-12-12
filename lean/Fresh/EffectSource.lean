import Fresh.EffectLambda

/-! A source fragment after name and value-shape resolution. No
    boundary identifiers or casts in the grammar. Application selects
    its calling convention from the operand shapes. -/
namespace Fresh.Effect

inductive Input where
  | omitted
  | listed (parents : List Nat)
  | wildcard

def Input.permission : Input → Permission
  | .omitted => .hidden
  | .listed ps => .only ps
  | .wildcard => .glob

def Shape.latent : Shape → Bool
  | .atom => false
  | .pair a b => a.latent || b.latent
  | .plain .. | .handler .. => true

inductive Source : List Shape → Shape → Type where
  | var (i : Ref Γ a) : Source Γ a
  | lit (x : Nat) : Source Γ .atom
  | send (k : Request) (x : Source Γ .atom) : Source Γ .atom
  /-- A resolved request's local endofunction type. Erased at runtime. -/
  | endo (t : Interval.Named.Term) (f : Source Γ (.plain .atom .atom)) :
      Source Γ (.plain .atom .atom)
  | bind (x : Source Γ a) (y : Source (a :: Γ) b) : Source Γ b
  | branch (test : Nat → Bool) (x : Source Γ .atom)
      (yes no : Source Γ a) : Source Γ a
  | pair (x : Source Γ a) (y : Source Γ b) : Source Γ (.pair a b)
  | fst (x : Source Γ (.pair a b)) : Source Γ a
  | snd (x : Source Γ (.pair a b)) : Source Γ b
  | fn (ann : Input) (body : Source (a :: Γ) b) : Source Γ (.plain a b)
  | consumer (ann : Input) (body : Source (a :: Γ) b) : Source Γ (.handler a b)
  | app (f : Source Γ r) (x : Source Γ a) : Source Γ b
  | handle (k : Key) (pat : Pattern) (x : Source Γ a)
      (arm : Source (.atom :: .plain .atom a :: Γ) a) : Source Γ a

namespace Source
variable {Γ : List Shape} {a b r : Shape}

/-- An application is strict, suspended, or needs the ordinary
    function as a consumer. The latter two uses of force in the
    target are determined entirely by operand shapes. -/
def apply? (b : Shape) (f : Plan Γ r) (x : Plan Γ a) : Option (Plan Γ b) :=
  if h : r = .plain a b then some (Plan.pipe x (h ▸ f))
  else if h : r = .handler a b then some (Plan.call (h ▸ f) x)
  else match a, x with
    | .plain l t, g =>
      if h : r = .plain (.handler l t) b then some (Plan.pass (h ▸ f) g)
      else none
    | _, _ => none

def Applicable (r a b : Shape) := r = .plain a b ∨ r = .handler a b ∨
  ∃ u v, a = .plain u v ∧ r = .plain (.handler u v) b

theorem apply_exact (f : Plan Γ r) (x : Plan Γ a) (b) :
    (apply? b f x).isSome = true ↔ Applicable r a b := by
  unfold apply? Applicable
  split
  · exact iff_of_true rfl (.inl (by assumption))
  · split
    · exact iff_of_true rfl (.inr (.inl (by assumption)))
    · rename_i no1 no2
      simp only [no1,no2,false_or]
      cases a <;> simp
      simp [and_assoc]

def lower {Γ a} : Source Γ a → Option (Plan Γ a)
  | .var i => some (.var i)
  | .lit x => some (.lit x)
  | .send k x => return .send k (← x.lower)
  | .endo _ f => f.lower
  | .bind x y => return .bind (← x.lower) (← y.lower)
  | .branch test x yes no => return .branch test (← x.lower) (← yes.lower) (← no.lower)
  | .pair x y => return .pair (← x.lower) (← y.lower)
  | .fst x => return .fst (← x.lower)
  | .snd x => return .snd (← x.lower)
  | .fn (a := dom) ann body => do
    let p ← body.lower
    return .fn (if dom.latent then .region ann.permission p else p)
  | .consumer ann body => return .consumer (.region ann.permission (← body.lower))
  | .app f x => do apply? _ (← f.lower) (← x.lower)
  | .handle k pat x arm => return .handle k pat (← x.lower) (← arm.lower)

def Well {Γ a} : Source Γ a → Prop
  | .var _ | .lit _ => True
  | .send _ x | .endo _ x | .fst x | .snd x | .fn _ x | .consumer _ x => x.Well
  | .branch _ x yes no => x.Well ∧ yes.Well ∧ no.Well
  | .bind x y | .pair x y | .handle _ _ x y => x.Well ∧ y.Well
  | .app (r := fty) (a := arg) f x => f.Well ∧ x.Well ∧ Applicable fty arg a

theorem lower_exact (e : Source Γ a) : e.lower.isSome = true ↔ e.Well := by
  induction e with
  | var | lit => exact iff_of_true rfl trivial
  | endo _ x ih => exact ih
  | send _ x ih | fst x ih | snd x ih | fn _ x ih | consumer _ x ih =>
    rw [Well,← ih,lower]
    cases x.lower <;> simp
  | branch _ x yes no hx hy hn =>
    rw [Well,← hx,← hy,← hn,lower]
    cases x.lower <;> cases yes.lower <;> cases no.lower <;> simp
  | bind x y hx hy | pair x y hx hy | handle _ _ x y hx hy =>
    rw [Well,← hx,← hy,lower]
    cases x.lower <;> cases y.lower <;> simp
  | app f x hf hx =>
    rw [Well,← hf,← hx,lower]
    cases f.lower <;> cases x.lower <;> simp [apply_exact]

end Source
end Fresh.Effect
