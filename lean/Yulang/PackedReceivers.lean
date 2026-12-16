import Yulang.ClosedReceivers

/-! Flat prefix schemes for nominal receiver types. Each application
records its declaration and arity once. Decoding runs right to left,
so the next argument is always at the top of the stack. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Receivers.Packed

open Roles (Term Subst Goal substArgs argsSize)
open DictionaryParameters

inductive Token where
  | parameter (index : Nat)
  | head (decl arity : Nat)

mutual
  def emitTerm : Term → List Token → List Token
    | .var i, acc => .parameter i :: acc
    | .app h ts, acc => .head h ts.length :: emitArgs ts acc
  def emitArgs : List Term → List Token → List Token
    | [], acc => acc
    | t :: ts, acc => emitTerm t (emitArgs ts acc)
end

def step (stack : List Term) : Token → List Term
  | .parameter i => .var i :: stack
  | .head h n => .app h (stack.take n) :: stack.drop n

def read (tokens : List Token) (stack : List Term) := tokens.reverse.foldl step stack

theorem read_cons (token : Token) (rest : List Token) (stack : List Term) :
    read (token :: rest) stack = step (read rest stack) token := by
  simp [read]

mutual
  theorem read_term (t : Term) (acc : List Token) (stack : List Term) :
      read (emitTerm t acc) stack = t :: read acc stack := by
    cases t with
    | var i => rw [emitTerm,read_cons]; rfl
    | app h ts =>
      rw [emitTerm,read_cons,read_args ts acc stack]
      simp [step]
  theorem read_args (ts : List Term) (acc : List Token) (stack : List Term) :
      read (emitArgs ts acc) stack = ts ++ read acc stack := by
    cases ts with
    | nil => rfl
    | cons a ts => rw [emitArgs,read_term,read_args ts]; rfl
end

mutual
  theorem term_length (t : Term) (acc : List Token) :
      (emitTerm t acc).length = t.size + acc.length := by
    cases t with
    | var i => simp [emitTerm, Term.size, Nat.add_comm]
    | app h ts => rw [emitTerm,List.length_cons,args_length ts,Term.size]; omega
  theorem args_length (ts : List Term) (acc : List Token) :
      (emitArgs ts acc).length = argsSize ts + acc.length := by
    cases ts with
    | nil => simp [emitArgs,argsSize]
    | cons a ts => rw [emitArgs,term_length,args_length ts,argsSize]; omega
end

def reopen (t : Term) := read (emitTerm t []) []

theorem exact (t : Term) : reopen t = [t] := by
  rw [reopen, read_term]; rfl

theorem specialize (nodes : List Node) {t : Table} (built : build nodes = some t)
    (c : Cell) (mem : c ∈ t) (ρ : Subst) :
    reopen (c.openAt ρ) = [c.term.subst ρ] := by
  rw [exact, c.exact (build_valid nodes built c mem)]

def restore (gs : List Goal) : List Goal :=
  gs.map fun g => ⟨g.role,read (emitArgs g.args []) []⟩

theorem restore_eq (gs : List Goal) : restore gs = gs := by
  simp [restore, read_args, show read [] [] = [] from rfl]


variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
variable (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)

def reopenScheme (s : Scheme n Key α) : Scheme n Key α :=
  {s with requires := restore s.requires}

def inferPacked :=
  infer δ p Γ ctx {src with requires := restore src.requires}

/-- A client can consume the reopened public requirements. The method
catalog, local type variables, and every argument position are unchanged. -/
theorem sound (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : inferPacked δ p Γ ctx src = some out)
    (typed : Instance δ (reopenScheme (scheme δ Γ out)) σ c)
    (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    RecursiveExecution.LinkedDecls δ.core := by
  simp only [inferPacked, restore_eq] at ok
  simp only [reopenScheme, restore_eq] at typed
  exact QualifiedExecution.sound δ p Γ ctx src out σ c env depth valid ok typed inputs

end Yulang.UnifiedInference.QualifiedExecution.Receivers.Packed
