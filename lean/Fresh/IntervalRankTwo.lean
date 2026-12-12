import Fresh.IntervalUniversalNames

/-! Annotated rank-two struct fields (§4.6). The environment of the
    constructor is fixed before each field-local quantifier. Even a
    coincident number cannot capture an outer binding by accident. -/
namespace Fresh.Interval.RankTwo
open Named (Term Value eval)
open LetPoly (outer inner weave rename literal)
open Universal (Agree assumptions verifies)

structure Field where
  ty : Term
  rhs : LetPoly.Expr

structure Record where
  params : List Nat
  inputs : List Term
  fields : List Field

def localType (params : List Nat) (ρ τ : Named.Env) : Named.Env :=
  fun i => if i ∈ params then ρ i else τ i

theorem fixed (params ρ τ) : Agree params (localType params ρ τ) ρ :=
  fun _ m => ite_eq_left m

theorem recover {params σ ρ} (h : Agree params σ ρ) : localType params ρ σ = σ := by
  funext i
  by_cases m : i ∈ params
  · exact (ite_eq_left m).trans (h _ m).symm
  · exact ite_eq_right m

def Builds (d : Center.Declarations) (r : Record) (ρ : Named.Env) :=
  ∀ f ∈ r.fields, ∀ σ, Agree r.params σ ρ →
    LetPoly.Typing d (assumptions r.inputs ρ) f.rhs (eval σ f.ty)

def slot (params : List Nat) (i : Nat) := if i ∈ params then outer i else inner i

def generic (d : Center.Declarations) (r : Record) :=
  r.fields.all fun f => verifies d (r.inputs.map (rename outer)) f.rhs (rename (slot r.params) f.ty)

theorem separate (params σ) :
    σ ∘ slot params = localType params (σ ∘ outer) (σ ∘ inner) := by
  funext i
  simp only [Function.comp_apply,slot,localType]
  split <;> rfl

theorem outer_inputs (ts σ) :
    assumptions (ts.map (rename outer)) σ = assumptions ts (σ ∘ outer) := by
  simp only [assumptions,List.map_map,Function.comp_def,LetPoly.rename_exact]

theorem generic_exact (d r) : generic d r = true ↔ ∀ ρ, Builds d r ρ := by
  simp only [generic,List.all_eq_true,Universal.verifies_exact,
    outer_inputs,LetPoly.rename_exact,separate]
  constructor
  · intro all ρ f m τ agree
    have h := all _ m (weave ρ τ)
    rw [show weave ρ τ ∘ outer = ρ by funext i; simp,
        show weave ρ τ ∘ inner = τ by funext i; simp,recover agree] at h
    exact h
  · exact fun all f m σ => all _ f m _ (fixed _ _ _)

/-- At one construction site, instantiate only the struct parameters.
    The field-local variables are still universally quantified. -/
def close (params : List Nat) (ρ : Named.Env) (t : Term) : Term :=
  Universal.subst (fun i => if i ∈ params then literal (ρ i) else .var i) t

def check (d : Center.Declarations) (r : Record) (ρ : Named.Env) :=
  r.fields.all fun f =>
    verifies d (r.inputs.map (literal ∘ eval ρ)) f.rhs (close r.params ρ f.ty)

theorem close_exact (params ρ t σ) :
    eval σ (close params ρ t) = eval (localType params ρ σ) t := by
  rw [close,← Universal.subst_eval,Universal.compose,← Universal.subst_eval]
  apply Universal.depends
  intro i _
  unfold localType
  simp only [Function.comp_apply,Universal.subst_eval]
  split <;> simp [LetPoly.eval_literal,eval]

theorem inputs_exact (ts ρ σ) :
    assumptions (ts.map (literal ∘ eval ρ)) σ = assumptions ts ρ := by
  simp only [assumptions,List.map_map,Function.comp_def,LetPoly.eval_literal]

theorem check_exact (d r ρ) : check d r ρ = true ↔ Builds d r ρ := by
  simp only [check,List.all_eq_true,Universal.verifies_exact,inputs_exact,close_exact]
  constructor
  · intro all f m σ agree
    simpa only [recover agree] using all f m σ
  · exact fun h f m σ => h f m _ (fixed _ _ _)

theorem specialize (d r) : generic d r = true ↔ ∀ ρ, check d r ρ = true := by
  simp only [generic_exact,check_exact]

end Fresh.Interval.RankTwo
