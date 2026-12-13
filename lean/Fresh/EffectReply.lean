import Fresh.UnionActionSize
import Fresh.EffectCaseOrder

/-! Expressions in the operation and value arms of a shallow handler.
    A conditional does not introduce a source-level binding. A reply
    can compute its own argument, including by resuming the same k. -/
namespace Fresh.Effect.Branch

inductive Reply (n : Nat) where
  | lit (v : Value)
  | var (i : Nat)
  | bind (a b : Reply n)
  | test (c a b : Reply n)
  | zero (a : Reply n)
  | send (o : Mark n) (b : Bool)
  | resume (v : Nat)
  | apply (a : Reply n)

end Fresh.Effect.Branch

namespace Fresh.Effect.Branch.Reply
variable {n : Nat}

def run (σ : Store n) : Reply n → Run n
  | .lit v => .ret (some v)
  | .var i => .ret σ.vars[i]?
  | .bind x y => (run σ x).bind fun a => match a with
    | some v => run (σ.put v) y
    | none => .ret none
  | .test c a b => (run σ c).bind fun v => match v with
    | some (.bit true) => run σ a
    | some (.bit false) => run σ b
    | _ => .ret none
  | .zero a => (run σ a).bind fun v => match v with
    | some (.int i) => .ret (some (.bit (i == 0)))
    | _ => .ret none
  | .send o b => .ask o (encode b) fun i => .ret (some (.int i))
  | .resume i => match σ.cont with
    | k::_ => k i
    | [] => .ret none
  | .apply a => (run σ a).bind fun v => match v,σ.cont with
    | some (.int i), k::_ => k i
    | _,_ => .ret none

def Typing (Γ : Ctx n) : Reply n → Summary n → Prop
  | .lit v,s => s = ⟨widen v,[]⟩
  | .var i,s => ∃ d, Γ.vars[i]? = some d ∧ (⟨d,[]⟩ : Summary n) = s
  | .bind a b,s => ∃ u v, Typing Γ a u ∧ Typing (Γ.put u.vals) b v ∧ u.keep v = s
  | .test c a b,s => ∃ t u v, Typing Γ c t ∧ (∀ x ∈ t.vals, x ∈ booleans) ∧
      Typing Γ a u ∧ Typing Γ b v ∧ t.keep (u.merge v) = s
  | .zero a,s => ∃ u, Typing Γ a u ∧ (∀ p ∈ u.vals, p = .int ()) ∧
      (⟨booleans,u.row⟩ : Summary n) = s
  | .send o _,s => s = ⟨[.int ()],[o]⟩
  | .resume _,s => Γ.cont[0]? = some s
  | .apply a,s => ∃ u v, Typing Γ a u ∧ (∀ p ∈ u.vals, p = .int ()) ∧
      Γ.cont[0]? = some v ∧ u.keep v = s

abbrev Slots := Nat → Nat

def lift (ρ : Slots) : Slots
  | 0 => 0
  | i+1 => ρ i + 1

def skip (ρ : Slots) : Slots := fun i => ρ i + 1

def arms (a b : Term n) : ValueArms n :=
  .cons (.bit true) a none (.cons (.bit false) b none .nil)

def lower (ρ : Slots) : Reply n → Term n
  | .lit v => .lit v
  | .var i => .var (ρ i)
  | .bind a b => .bind (lower ρ a) (lower (lift ρ) b)
  | .test c a b => .casesOf (lower ρ c) (arms (lower (skip ρ) a) (lower (skip ρ) b))
  | .zero a => .isZero (lower ρ a)
  | .send o b => .send o b
  | .resume i => .resume 0 i
  | .apply a => .bind (lower ρ a) (.resumeVar 0 0)

def Aligned {α : Type} (ρ : Slots) (xs ys : List α) := ∀ i, ys[ρ i]? = xs[i]?

theorem Aligned.lift {α : Type} {ρ} {xs ys : List α} (ok : Aligned ρ xs ys) (x) :
    Aligned (Reply.lift ρ) (x::xs) (x::ys) := by
  rintro (_|i)
  · rfl
  · simp only [Reply.lift,List.getElem?_cons_succ,ok i]

theorem Aligned.skip {α : Type} {ρ} {xs ys : List α} (ok : Aligned ρ xs ys) (y) :
    Aligned (Reply.skip ρ) xs (y::ys) := by
  intro i
  simp only [Reply.skip,List.getElem?_cons_succ,ok i]


theorem pick (σ : Store n) (a b : Term n) (v) :
    Returns.run (some (arms a b).compile) σ v =
      match v with
      | some (.bit true) => a.run (σ.put (.bit true))
      | some (.bit false) => b.run (σ.put (.bit false))
      | _ => .ret none := by
  rcases v with _|⟨i|f|_⟩
  · rfl
  · rfl
  · cases f <;> rfl
  · rfl

theorem evaluation (e : Reply n) {ρ} {σ τ : Store n} (env : Aligned ρ σ.vars τ.vars)
    (ks : τ.cont = σ.cont) : (lower ρ e).run τ = run σ e := by
  induction e generalizing ρ σ τ with
  | lit | send => rfl
  | var i => exact congrArg Trace.ret (env i)
  | resume i =>
    simp only [lower,run,Term.run,Term.compile,Code.resume,ks]
    cases σ.cont <;> rfl
  | bind a b ia ib =>
    change ((lower ρ a).run τ).bind _ = _
    rw [run,ia env ks]
    apply congrArg (Trace.bind _)
    funext arg
    cases arg
    · rfl
    rename_i v
    exact ib (σ := σ.put v) (τ := τ.put v) (env.lift v) ks
  | zero a ih =>
    change ((lower ρ a).run τ).bind _ = _
    rw [run,ih env ks]
    apply congrArg (Trace.bind _)
    funext x
    rcases x with _|⟨_|_|_⟩ <;> rfl
  | test c a b ic ia ib =>
    let t := lower (skip ρ) a
    let f := lower (skip ρ) b
    change ((lower ρ c).run τ).bind (Returns.run (some (arms t f).compile) τ) = _
    rw [run,ic env ks]
    apply congrArg (Trace.bind _)
    funext v
    rw [pick]
    cases v with
    | none => rfl
    | some x =>
      cases x with
      | bit w =>
        cases w
        · exact ib (τ := τ.put (.bit false)) (env.skip _) ks
        · exact ia (τ := τ.put (.bit true)) (env.skip _) ks
      | _ => rfl
  | apply a ih =>
    change ((lower ρ a).run τ).bind _ = _
    rw [run,ih env ks]
    apply congrArg (Trace.bind _)
    funext x
    simp only [Term.compile,Code.resumeVar,Code.resume,Store.put,ks]
    cases σ.cont <;> rcases x with _|⟨_|_|_⟩ <;> rfl

end Fresh.Effect.Branch.Reply
