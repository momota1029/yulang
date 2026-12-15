import Yulang.InfiniteOperationalCorrespondence

/-!
One entry for the resolved core in §8 of the unified inference design.
The code of a binding is evaluated once, including when the static
environment admits different instances of its result. The constraints
and runtime use the existing signed shallow-handler semantics.
-/

namespace Yulang.UnifiedInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase signatureTerms)
open Inference (Comp CompTerm TyTerm RowTerm extend extend_none extend_some fresh₀ fresh₁ lift₂)
open RecursiveEffects (SchemeEnv Scheme Formula generate BindingTyping)

variable {n : Nat} {Key Atom α : Type}

/-- A flag records whether a parameter binds without starting a
computation. The last argument always enters the body. -/
def valuePrefix : List Bool → Nat
  | true :: y :: ys => 1 + valuePrefix (y :: ys)
  | _ => 0

/-- Metadata from the resolved declaration at each head. Application
preserves the independent declaration of a partial used as its argument. -/
inductive Stages where
  | head (flags : List Bool)
  | apply (function argument : Stages)

-- Some 0 means a value that cannot bind another argument without a
-- computation. None is a computation, including a saturated call.
private def remaining : RecursiveEffects.Expr Key Key (Fin n) → Stages → Option Nat
  | .app f x, .apply hf hx => do
      let .succ rest ← remaining f hf | none
      let _ ← remaining x hx
      return rest
  | .var _, .head stages | .lam _, .head stages => some (valuePrefix stages)
  | e, _ => if e.isValue then some 0 else none

def nonexpansive (stages : Stages) (e : RecursiveEffects.Expr Key Key (Fin n)) : Bool :=
  (remaining e stages).isSome

inductive Block (n : Nat) (Key Atom : Type) : List Shape → Shape → Type where
  | last : Expr n Key Atom Γ s → Block n Key Atom Γ s
  | bind : Stages → Expr n Key Atom Γ a → Block n Key Atom (a :: Γ) s → Block n Key Atom Γ s

variable {Γ : List Shape} {s : Shape}

def code {Γ : List Shape} : Block n Key Atom Γ s → Expr n Key Atom Γ s
  | .last term => term
  | .bind _ rhs body => .letE rhs (code body)

private def template (ctx : SchemeEnv Key (Fin n) α)
    (rhs : RecursiveEffects.Expr Key Key (Fin n)) : Scheme Key (Fin n) α :=
  .and (generate (signatureTerms Key (Option α)) ctx.lift rhs (CompTerm.pure (.var none)))
    (.rowLe .empty (.var none))

/-- All uses of a monomorphic binding refer to the first existential slot.
A value template instead quantifies a local slot at each lookup. -/
def constraints {Γ : List Shape} {α : Type} (ctx : SchemeEnv Key (Fin n) α) :
    Block n Key Atom Γ s → CompTerm α → Formula Key (Fin n) α
  | .last term, out => generate (signatureTerms Key α) ctx (erase term) out
  | .bind stages rhs body, out =>
    let e := erase rhs
    if nonexpansive stages e then
      .and (.existsSlot (generate (signatureTerms Key (Option α)) ctx.lift e
        (CompTerm.pure (.var none)))) (constraints (template ctx e :: ctx) body out)
    else
      let outer := RecursiveEffects.env₂ ctx
      .existsSlot (.existsSlot (.and
        (generate (signatureTerms Key (Option (Option α))) outer e fresh₀)
        (.and (constraints (Scheme.mono (CompTerm.pure fresh₀.ty) :: outer) body fresh₁)
          (Formula.compLe ⟨fresh₁.ty, .join fresh₀.row fresh₁.row⟩ (lift₂ out)))))

def infer (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s) :
    Scheme Key (Fin n) α :=
  constraints ctx.lift block (CompTerm.var none)

def SafePrefix (result : CoreComp n Key) : Nat → Tree n Key Atom s → Prop
  | 0, _ => True
  | _ + 1, .pure value => TypeHolds result.1 s value
  | depth + 1, .request mark _ resume =>
      result.2 mark ∧ ∀ answer, SafePrefix result depth (resume answer)

private abbrev Related (ρ : α → Comp (Model n Key))
    (ctx : SchemeEnv Key (Fin n) α) (bs : List (CoreBinding n Key)) :=
  RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key) ρ ctx bs

private theorem term_correct (term : Expr n Key Atom Γ s) {ρ : α → Comp (Model n Key)}
    {ctx bs} (related : Related ρ ctx bs) (out : CompTerm α) :
    (generate (signatureTerms Key α) ctx (erase term) out).Holds
      (Model n Key) (rowView n Key) ρ ↔ CoreTyping bs (erase term) (out.eval (Model n Key) ρ) :=
  RecursiveEffects.generate_models_iff_typing _ _ _ _ _ _ _ _ _ related (fun _ => rfl)

variable [DecidableEq Key]

private theorem block_correct (block : Block n Key Atom Γ s)
    {ρ : α → Comp (Model n Key)} {ctx bs} (related : Related ρ ctx bs) (out : CompTerm α)
    (runtime : Env (Tree n Key Atom) Γ) (environment : Environment bs runtime)
    (solution : (constraints ctx block out).Holds (Model n Key) (rowView n Key) ρ) :
    CompHolds (out.eval (Model n Key) ρ) (eval runtime (code block)) := by
  induction block generalizing α ρ ctx bs with
  | last term =>
      exact erasure_typing_sound term _ _ ((term_correct term related out).mp solution)
        runtime environment
  | bind stages rhs body ih =>
      simp only [constraints] at solution
      simp only [code, eval]
      split at solution
      · have valueTyping (c : Comp (Model n Key)) :
            (generate (signatureTerms Key (Option α)) ctx.lift (erase rhs)
              (CompTerm.pure (.var none))).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
            CoreTyping bs (erase rhs) (Comp.pure (Model n Key) c.1) := by
          simpa only [CompTerm.eval_pure, TyTerm.eval, extend_none] using
            term_correct rhs (related.lift c) (CompTerm.pure (.var none))
        have poly (c : Comp (Model n Key)) :
            (template ctx (erase rhs)).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
              CoreBindingTyping (.poly (erase rhs) bs) c := by
          simp only [template, Formula.Holds, valueTyping, RowTerm.eval, extend_none,
            CoreBindingTyping, BindingTyping.poly_iff]
        simp only [Formula.Holds] at solution
        obtain ⟨⟨c, first⟩, rest⟩ := solution
        have valid := erasure_typing_sound rhs _ _ ((valueTyping c).mp first) runtime environment
        obtain ⟨v, evaluation⟩ := empty_bound_is_pure _ valid.1
        simp only [evaluation, Computation.bind]
        apply ih (related.cons poly) out _ _ rest
        apply environment.cons
        intro instanceType checked
        cases checked with
        | poly typed _ =>
            have instanceValid := erasure_typing_sound rhs _ _ typed runtime environment
            rw [evaluation] at instanceValid
            exact comp_pure _ _ instanceValid.2
      · simp only [Formula.Holds] at solution
        obtain ⟨a, b, first, rest, upper⟩ := solution
        have lifted := (related.lift a).lift b
        have typed := (term_correct rhs lifted fresh₀).mp first
        simp only [fresh₀, CompTerm.eval_var, extend_some, extend_none] at typed
        have bound : Comp.le (Model n Key) (b.1, (Model n Key).join a.2 b.2)
            (out.eval (Model n Key) ρ) := by
          simpa [Formula.compLe, Formula.Holds, Comp.le, CompTerm.eval, CompTerm.var,
            CompTerm.rename, fresh₀, fresh₁, lift₂, TyTerm.eval, RowTerm.eval, Function.comp_def]
            using upper
        apply comp_mono bound
        apply comp_bind (erasure_typing_sound rhs _ _ typed runtime environment)
        intro v valid
        have mono := lifted.mono (CompTerm.pure fresh₀.ty)
        simp only [CompTerm.eval_pure, fresh₀, CompTerm.var, TyTerm.eval, extend_some,
          extend_none] at mono
        let stored := Comp.pure (Model n Key) a.1
        have holds := ih mono fresh₁ _
          (environment.mono stored (.pure v) (comp_pure stored v valid)) rest
        simpa only [fresh₁, CompTerm.eval_var, extend_none] using holds

/-- Denotation of the public context. The symbolic and declarative
environments have the same lookups and the runtime supplies each one. -/
def EnvRel (ctx : SchemeEnv Key (Fin n) α) (ρ : α → Comp (Model n Key))
    (runtime : Env (Tree n Key Atom) Γ) : Prop :=
  ∃ bs, Related ρ ctx bs ∧ Environment bs runtime

def Instance (scheme : Scheme Key (Fin n) α) (ρ : α → Comp (Model n Key))
    (result : Comp (Model n Key)) : Prop :=
  scheme.Holds (Model n Key) (rowView n Key) (extend ρ result)

/-- Open resolved blocks, all instances and all finite observations.
Payload and answer have the single atomic carrier of OperationalTyping.
This is soundness of the constraints. Satisfiability and preservation
by Rust's finite representation are separate proof obligations. -/
theorem sound (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → Comp (Model n Key)) (result : Comp (Model n Key))
    (runtime : Env (Tree n Key Atom) Γ) (depth : Nat)
    (instanceOk : Instance (infer ctx block) ρ result)
    (inputs : EnvRel ctx ρ runtime) :
    SafePrefix result depth (eval runtime (code block)) := by
  obtain ⟨bs, related, environment⟩ := inputs
  have checked := block_correct block (related.lift result) (CompTerm.var none)
    runtime environment instanceOk
  have valid : CompHolds result (eval runtime (code block)) := by
    simpa only [CompTerm.eval_var, extend_none] using checked
  suffices observe : ∀ (d : Nat) (tree : Tree n Key Atom s),
      CompHolds result tree → SafePrefix result d tree from observe depth _ valid
  intro d
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
      intro tree h
      cases tree with
      | pure v => exact h.2
      | request mark payload resume =>
          exact ⟨h.1.1, fun answer => ih (resume answer) ⟨h.1.2 answer, h.2 answer⟩⟩

-- The same arrow result does not justify crossing a default or a body.
example : nonexpansive (.apply (.head [true, true]) (.head []))
    (.app (.var 0) (.lit .unit) : RecursiveEffects.Expr Nat Nat (Fin 1)) = true := rfl
example : nonexpansive (.apply (.head [false, true]) (.head []))
    (.app (.var 0) (.lit .unit) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl
example : nonexpansive (.apply (.head [true]) (.head []))
    (.app (.var 0) (.var 0) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl
example : nonexpansive (.apply (.head [true, true]) (.head []))
    (.app (.var 0) (.request 0 (.lit .unit)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl

example : nonexpansive (.apply (.head [true, true]) (.apply (.head [true, true]) (.head [])))
    (.app (.var 0) (.app (.var 0) (.lit .unit)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = true := rfl
example : nonexpansive (.apply (.head [true, true]) (.apply (.head [true]) (.head [])))
    (.app (.var 0) (.app (.var 1) (.var 1)) : RecursiveEffects.Expr Nat Nat (Fin 1)) = false := rfl

-- A single saved (λ _ y => y) unit admits every identity instance,
-- including an arbitrary signed row on the remaining argument.
example (t : Comp (Model n Key)) :
    Instance (template (n := n) (Key := Key) []
      (.app (.lam (.lam (.var 0))) (.lit .unit))) (α := Empty) Empty.elim
      (Comp.pure (Model n Key) (Comp.arrow (Model n Key) t t)) := by
  let unit : Comp (Model n Key) := Comp.pure (Model n Key) (.base .unit)
  let result := Comp.pure (Model n Key) (Comp.arrow (Model n Key) t t)
  have refl (a : Comp (Model n Key)) : Comp.le (Model n Key) a a :=
    ⟨.refl _, fun _ h => h⟩
  simp only [Instance, template, Formula.Holds]
  refine ⟨?_, fun _ h => h⟩
  apply (RecursiveEffects.generate_models_iff_typing (Model n Key) (rowView n Key)
    (signatures n Key) _ _ _ [] _ _ (RecursiveEffects.EnvRel.nil _ _ _ _) (fun _ => rfl)).mpr
  apply RecursiveEffects.Typing.app (a := unit) (b := result) (ef := (Model n Key).empty)
  · apply RecursiveEffects.Typing.lam (a := unit) (b := result)
    · apply RecursiveEffects.Typing.lam (a := t) (b := t)
      · exact .var rfl (.mono (refl t))
      · exact refl result
    · exact refl _
  · exact .lit (refl unit)
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

end Yulang.UnifiedInference
