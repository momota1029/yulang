import Yulang.Manuscript

/-! An ordered document can evaluate a local initializer without drawing
a paragraph. A compound leaf has zero or more expression holes, all
evaluated before a single dictionary call. The input is the resolved
schedule, not the parser. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Manuscript.Bindings
open InlineTree DictionaryParameters
open Roles (Term Goal)
open RowInference (RowExpr)
open RecursiveRows (algebra)

abbrev Expr (n : Nat) (Key α : Type) := RowExpr Key (Fin n) α

inductive Step (n : Nat) (Key α : Type) where
  | eval (rhs : Expr n Key α)
  | draw (role : Nat) (element : Term)

variable {n : Nat} {Key Atom α : Type}

def compound (holes : List (Expr n Key α)) (role : Nat) (element : Term) :
    List (Step n Key α) := holes.map .eval ++ [.draw role element]

def demand (f : Term) : Step n Key α → Option Goal
  | .eval _ => none
  | .draw r x => some ⟨r, [f, x]⟩

theorem compound_demand (holes : List (Expr n Key α)) (role : Nat) (f x : Term) :
    (compound holes role x).filterMap (demand f) = [⟨role, [f, x]⟩] := by
  induction holes with
  | nil => rfl
  | cons h t ih => exact ih

def effect (f : Term) : Step n Key α → RowExpr Key (Fin n) (Goal ⊕ α)
  | .eval rhs => rhs.subst fun v => .var (.inr v)
  | .draw r x => .var (.inl ⟨r, [f, x]⟩)

def total (f : Term) : List (Step n Key α) → RowExpr Key (Fin n) (Goal ⊕ α)
  | [] => .empty
  | s :: ss => .union (effect f s) (total f ss)

variable (ss : List (Step n Key α)) (actions : List Action) (σ : Assignment n Key α)

theorem exact_row (f : Term) (o : Directed.Occurrence n Key) :
    (total f ss).eval (algebra n Key) (rows σ) o ↔
    (∃ rhs, Step.eval rhs ∈ ss ∧ rhs.eval (algebra n Key) (fun v => (σ.outer v).2) o) ∨
    (∃ g ∈ ss.filterMap (demand f), σ.row (g.subst σ.nominal) o) := by
  induction ss with
  | nil => simp [total, RowExpr.eval, algebra]
  | cons s ss ih =>
    change ((effect f s).eval (algebra n Key) (rows σ) o ∨ _) ↔ _
    rw [ih]
    cases s with
    | eval rhs =>
      rw [effect, RowExpr.eval_subst]
      simp [List.filterMap, demand, RowExpr.eval, rows]
      grind
    | draw r x =>
      simp [effect, List.filterMap, demand, RowExpr.eval, rows]
      grind

def program (body : RecursiveExecution.Program n Key Atom) : Source n Key Atom :=
  ⟨(formats actions).flatMap fun f => ss.filterMap (demand f), body⟩

/-- SafePrefix is for the supplied recursive program. The additional
claims are about obligations and pre-handler rows of the schedule. -/
theorem sound [DecidableEq Key] (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (out : Artifact δ Γ α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx (program ss actions body) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ f ∈ formats actions,
      (∀ g ∈ ss.filterMap (demand f), Resolved δ σ (g.subst σ.nominal)) ∧
      ∀ o, (total f ss).eval (algebra n Key) (rows σ) o ↔
        (∃ rhs, Step.eval rhs ∈ ss ∧ rhs.eval (algebra n Key) (fun v => (σ.outer v).2) o) ∨
        (∃ g ∈ ss.filterMap (demand f), σ.row (g.subst σ.nominal) o) := by
  obtain ⟨safe, resolved, _⟩ :=
    QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid ok typed inputs
  refine ⟨safe, fun f mem => ⟨?_, exact_row ss σ f⟩⟩
  intro g hg
  exact resolved _ (.root _ (List.mem_flatMap.mpr ⟨f, mem, hg⟩))

end Yulang.UnifiedInference.QualifiedExecution.Manuscript.Bindings
