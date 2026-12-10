import Goal.SharedInferenceWitness
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedSourceChecksC711

def empty : Env := ⟨[],[]⟩
def walk : Nat → Expr → Expr
  | 0,e => e
  | n+1,e => .field (walk n e) 0

/-- The right-hand side is deliberately computed: both outputs read the
same local result, not two independent instantiations of a value let. -/
def doubleRead (n : Nat) : Expr :=
  .lam (.letE (.caseE (.lit .unit) [(.wildcard,.var 0)])
    (.record [(0,.field (walk n (.var 0)) 1),(1,.field (walk n (.var 0)) 2)]))

def raw (env : Env) (e : Expr) : Option Scheme :=
  (MixedMono.emit (n := MixedMono.bodyWidth env e) env (MixedMono.bank env e) [] 0 e).bind
    (fun p => if p.needs.isEmpty then some ⟨_,p.bounds,p.body⟩ else none)

def shared (n : Nat) : Bool := (raw empty (doubleRead n)).any SharedInferenceWitness.coalesces

#guard shared 1
#guard shared 4
#guard shared 18

def signed : Env := ⟨[⟨0,.arrow .int .bool⟩,⟨0,.arrow .bool .unit⟩],[]⟩
def nestedCall : Expr := .lam (.app (.var 2) (.app (.var 1) (.var 0)))

#guard (raw signed nestedCall).any SharedInferenceWitness.either

abbrev leafShape : RecordTy Empty .producer := .cons 1 .unit (.cons 2 .bool .nil)
abbrev outputs : RecordTy Empty .producer := .cons 0 .unit (.cons 1 .bool .nil)

def nest : Nat → MonoTy → MonoTy
  | 0,t => t
  | n+1,t => nest n (.record (.cons 0 t .nil))

theorem walk_typed (n : Nat) {ctx : List Binding} {e : Expr} {target : MonoTy}
    (typed : LocalTyping [] ctx e (nest n target)) :
    LocalTyping [] ctx (walk n e) target := by
  induction n generalizing target with
  | zero => exact typed
  | succ k ih => exact LocalTyping.field (ih (target := .record (.cons 0 target .nil)) typed)

theorem every_double_read_is_typed (n : Nat) :
    Typing empty (doubleRead n)
      (.arrow (PolarView.demandView (nest n (.record leafShape))) (.record outputs)) := by
  let p := nest n (.record leafShape)
  let ctx : List Binding := [.parameter (PolarView.demandView p)]
  have readR : LocalTyping [] ctx (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees _))
  have choose : LocalTyping [] ctx (.caseE (.lit .unit) [(.wildcard,.var 0)]) p :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 0),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl readR ArmsTyping.nil)
  have readY : LocalTyping [] (.mono p::ctx) (.var 0) p := LocalTyping.var rfl BindingTyping.mono
  have deep := walk_typed n (target := .record leafShape) readY
  have left : LocalTyping [] (.mono p::ctx) (.field (walk n (.var 0)) 1) (.unit : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume deep (RecordOrder.singletonProjection leafShape 1 .unit rfl))
  have right : LocalTyping [] (.mono p::ctx) (.field (walk n (.var 0)) 2) (.bool : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume deep (RecordOrder.singletonProjection leafShape 2 .bool rfl))
  exact LocalTyping.lam (LocalTyping.letMono choose
    (LocalTyping.record (.cons left (.cons right .nil))))

#guard shared 65

theorem checked_emission_reaches_public_lambda_unbounded (env : Env) (body : Expr) (s : Scheme)
    (emitted : raw env (.lam body) = some s)
    (passed : SharedInferenceWitness.coalesces s = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  have guard : LexicalWitness.checksSharedProjection s = true := passed
  have mixed : MixedMono.runLexical env (.lam body) = some s := by
    cases got : MixedMono.emit (n := MixedMono.bodyWidth env (.lam body))
        env (MixedMono.bank env (.lam body)) [] 0 (.lam body) with
    | none => simp [raw,got] at emitted
    | some packet =>
      have good : packet.needs = [] ∧
          (⟨MixedMono.bodyWidth env (.lam body),packet.bounds,packet.body⟩ : Scheme) = s := by
        simpa [raw,got] using emitted
      have yes : LexicalWitness.hasWitness s = true := by
        apply LexicalWitness.legacy_acceptance_preserved
        simp [LexicalWitness.previousCandidateOrder,guard]
      simp [MixedMono.runLexical,got,good.1,good.2,yes]
  obtain ⟨out,checked⟩ := AliasRoutes.lexical_succeeds_of_mixed_lambda _ _ _ mixed
  cases init : Impl.inferFast env (.lam body) with
  | ok previous => exact ⟨previous,Impl.keepBase _ _ _ (by simp [Impl.inferBase,init])⟩
  | error why => exact ⟨out,Impl.keepBase _ _ _ (by simp [Impl.inferBase,init,checked])⟩

/-- The historical in-range implication is retained for its callers. -/
theorem checked_emission_reaches_public_lambda (env : Env) (body : Expr) (s : Scheme)
    (emitted : raw env (.lam body) = some s)
    (passed : SharedInferenceWitness.coalesces s = true)
    (_sizes : s.parameters ≤ 384 ∧ s.bounds.length ≤ 384) :
    ∃ result, Impl.infer env (.lam body) = .ok result :=
  checked_emission_reaches_public_lambda_unbounded env body s emitted passed


def succeeds (e : Expr) : Bool :=
  match Impl.infer empty e with | .ok _ => true | .error _ => false

#guard succeeds (doubleRead 4)
#guard succeeds (doubleRead 18)
#guard succeeds (doubleRead 65)

def missingField : Expr :=
  .lam (.letE (.caseE (.lit .unit) [(.wildcard,.record [(1,.lit .unit)])])
    (.field (.var 0) 2))

#guard !succeeds missingField

/-- The parameters and all written bounds are kept. Whenever the
generated packet gets a certificate, the actual successful scheme
covers every declarative typing of the original term. -/
theorem checked_source_return_covers_unbounded (env : Env) (body : Expr) (s : Scheme)
    (emitted : raw env (.lam body) = some s)
    (passed : SharedInferenceWitness.coalesces s = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result ∧
      ∀ ty, Typing env (.lam body) ty → ∃ u, result.Instance u ∧ Subtype u ty := by
  obtain ⟨result,success⟩ := checked_emission_reaches_public_lambda_unbounded env body s emitted passed
  exact ⟨result,success,ApplyPrincipal.returned_is_principal _ _ _ success⟩

theorem checked_source_return_covers (env : Env) (body : Expr) (s : Scheme)
    (emitted : raw env (.lam body) = some s)
    (passed : SharedInferenceWitness.coalesces s = true)
    (_sizes : s.parameters ≤ 384 ∧ s.bounds.length ≤ 384) :
    ∃ result, Impl.infer env (.lam body) = .ok result ∧
      ∀ ty, Typing env (.lam body) ty → ∃ u, result.Instance u ∧ Subtype u ty :=
  checked_source_return_covers_unbounded env body s emitted passed

#print axioms checked_emission_reaches_public_lambda_unbounded
#print axioms checked_source_return_covers_unbounded

#print axioms checked_emission_reaches_public_lambda
#print axioms checked_source_return_covers

#print axioms every_double_read_is_typed

end Yulang.Goal.SharedSourceChecksC711
