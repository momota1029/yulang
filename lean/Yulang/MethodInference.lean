import Yulang.FieldInference
import Yulang.RolesAssoc

/-! §6. Resolved role calls in the same expression language as ordinary
declarations. A body refers to its immediate where dictionaries by
position. These positions are local to that body. -/
namespace Yulang.UnifiedInference.MethodInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)
open Roles RoleDictionaries
open FieldInference (Layout Head shapes Artifact Program)

variable {n : Nat} {Key Atom α : Type}

inductive Method (n : Nat) (Key Atom : Type) where
  | explicit (body : FieldInference.Term n Key Atom)
  | receiver (body : FieldInference.Term n Key Atom)

/-- One method per role with a curried argument for each input and
one named associated output. A reference is a rigid goal at this stage. -/
structure Decls (n : Nat) (Key Atom : Type) where
  visible : AssocEnv
  roles : RoleDecls
  decreasing : WellFormed visible.cores
  fields : Nat → Option (List Nat)
  layouts : Roles.Term → Option Layout
  result : Nat → Nat
  methods : Impl → Option (Method n Key Atom)
  references : Nat → Option Goal

variable (δ : Decls n Key Atom)

def ValidDecls : Prop :=
  AssocWellFormed δ.visible δ.roles ∧
  ∀ role, ∃ desc, (δ.roles role).assoc (δ.result role) = some desc

def expected (g : Goal) (answer : Roles.Term) : Option Layout := do
  let args ← g.args.mapM δ.layouts
  let out ← δ.layouts answer
  return args.foldr Layout.arrow out

def answer (g : Goal) :=
  assocOf δ.visible δ.roles δ.decreasing g (δ.result g.role)

/-- A unary impl binds the receiver at the layout of the selected input.
The same declaration can be instantiated with different field layouts. -/
def method (g : Goal) (i : Impl) : Option (FieldInference.Term n Key Atom) := do
  match ← δ.methods i with
  | .explicit src => return src
  | .receiver body =>
    let [arg] := g.args | none
    return .lam (← δ.layouts arg) body

theorem receiver_exact (g : Goal) (i : Impl) (body src : FieldInference.Term n Key Atom)
    (decl : δ.methods i = some (.receiver body)) :
    method δ g i = some src ↔
      ∃ arg layout, g.args = [arg] ∧ δ.layouts arg = some layout ∧ src = .lam layout body := by
  cases h : g.args with
  | nil => simp [method, decl, h]
  | cons arg rest =>
    cases rest with
    | nil => cases e : δ.layouts arg <;> simp [method, decl, h, e, eq_comm]
    | cons => simp [method, decl, h]

/-- The declaration and the layout are checked at every node of a
dictionary. Body names denote only the corresponding child evidence. -/
inductive Linked : Goal → Head n Key Atom → Prop where
  | method {g : Goal} {i : Impl} {ty : Roles.Term} {src : FieldInference.Term n Key Atom}
      {children : Nat → Option (Head n Key Atom)} {h : Head n Key Atom}
      (unique : candidates δ.visible.cores g = [i])
      (selected : answer δ g = some ty)
      (signature : expected δ g ty = some h.layout)
      (decl : method δ g i = some src)
      (body : FieldInference.Emits ⟨δ.fields, children⟩ [] src h.layout h.body)
      (domain : ∀ idx child, children idx = some child → idx < i.constraints.length)
      (used : ∀ idx child (ok : idx < i.constraints.length), children idx = some child →
          Linked (i.constraints[idx].subst (matchingSubst i.head g.args)) child) :
      Linked g h

abbrev Checked (g : Goal) := {h : Head n Key Atom // Linked δ g h}

/-- No search over implementations after resolution. A reference can
only open a strictly smaller constraint of the selected declaration. -/
def compile {g : Goal} (tree : Dictionary δ.visible.cores g) : Option (Checked δ g) :=
  match tree with
  | .impl i unique sub =>
    let children := fun idx : Nat =>
      if valid : idx < i.constraints.length then
        let need := i.constraints[idx]
        (compile (sub need (List.getElem_mem valid))).map Subtype.val
      else none
    match decl : method δ g i, selected : answer δ g with
    | some src, some ty =>
      match FieldInference.elaborate ⟨δ.fields, children⟩ [] src with
      | some built =>
        if ok : expected δ g ty = some built.layout then
          some ⟨⟨built.layout, built.expr⟩, .method unique selected ok decl built.derives (by
            intro idx child found
            by_cases ok : idx < i.constraints.length
            · exact ok
            · simp [children, ok] at found) (by
            intro idx child valid found
            simp only [children, dite_eq_left valid] at found
            obtain ⟨h, _, rfl⟩ := Option.map_eq_some_iff.mp found
            exact h.property)⟩
        else none
      | none => none
    | _, _ => none

def dispatch (g : Goal) : Option (Head n Key Atom) :=
  match decision : resolve δ.visible.cores δ.decreasing g with
  | .resolved =>
    let tree := buildResolved δ.visible.cores δ.decreasing g decision
    (compile δ tree).map Subtype.val
  | _ => none

theorem dispatch_evidence (g : Goal) (h : Head n Key Atom)
    (ok : dispatch δ g = some h) :
    resolve δ.visible.cores δ.decreasing g = .resolved ∧ Linked δ g h := by
  unfold dispatch at ok
  split at ok
  next decision =>
    obtain ⟨head, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨decision, head.property⟩
  all_goals contradiction

theorem associated_layout (valid : ValidDecls δ) (g : Goal) (h : Head n Key Atom)
    (ok : dispatch δ g = some h) :
    ∃ ty, answer δ g = some ty ∧ expected δ g ty = some h.layout ∧
      (∀ v, 0 < ty.occurrences v → 0 < argsOccurrences v g.args) ∧
      ∀ rhs, AssocDerives δ.visible δ.roles g (δ.result g.role) rhs → rhs = ty := by
  obtain ⟨resolved, evidence⟩ := dispatch_evidence δ g h ok
  obtain ⟨ty, selected, scope⟩ := assoc_total_closed δ.visible δ.roles δ.decreasing valid.1
    g _ resolved (valid.2 g.role)
  refine ⟨ty, selected, ?_, scope, ?_⟩
  · cases evidence with
    | method _ actual sig _ _ _ _ =>
      rw [answer, selected] at actual
      exact Option.some.inj actual ▸ sig
  · intro rhs derivation
    exact Option.some.inj ((assoc_derivation_agrees δ.visible δ.roles δ.decreasing valid.1
      g _ resolved derivation).symm.trans selected)

def declarations : FieldInference.Decls n Key Atom :=
  ⟨δ.fields, fun id => (δ.references id).bind (dispatch δ)⟩

def infer [DecidableEq Key] (Γ : List Layout) (ctx : SchemeEnv Key (Fin n) α)
    (src : Program n Key Atom) :=
  FieldInference.infer (declarations δ) Γ ctx src

/-- Resolution and method bodies are inputs to inference. Neither a
successful solver run on those bodies nor a dictionary is an external
premise of safety. -/
theorem sound [DecidableEq Key] (Γ : List Layout) (ctx : SchemeEnv Key (Fin n) α)
    (src : Program n Key Atom) (out : Artifact n Key Atom Γ α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : infer δ Γ ctx src = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (eval env out.code) ∧
    ∃ block, FieldInference.Compiles (declarations δ) Γ src out.layout block ∧
      code block = out.code ∧
      ∀ id h, (declarations δ).lookup id = some h →
        ∃ g ty, δ.references id = some g ∧ Linked δ g h ∧
          answer δ g = some ty ∧ expected δ g ty = some h.layout ∧
          ∀ rhs, AssocDerives δ.visible δ.roles g (δ.result g.role) rhs → rhs = ty := by
  obtain ⟨block, formed, erased, _⟩ := FieldInference.elaborated ok
  refine ⟨FieldInference.sound ok ρ c env depth typed inputs, block, formed, erased, ?_⟩
  intro id h found
  obtain ⟨g, ref, hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ty, selected, signature, _, unique⟩ := associated_layout δ valid g h hit
  exact ⟨g, ty, ref, (dispatch_evidence δ g h hit).2, selected, signature, unique⟩

section Checks
open Roles.Examples

-- Two where edges transmit a method returning a declared record. The
-- innermost body alone emits a request. No body is an Expr supplied
-- independently of its declaration.
private def demoImpls : AssocEnv where
  impls := goodImpls.map fun i => ⟨i, [(0,str)], by decide⟩
  coherent := by
    intro i hi j hj _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj
    rfl

def exampleDecls (slot owner : Nat) : Decls 1 Nat Nat where
  visible := demoImpls
  decreasing := goodImpls_wellFormed
  roles _ := {
    arity := 1
    assoc := fun name => if name = 0 then some none else none
    defaultsScoped := by intro name rhs h; split at h <;> simp_all }
  fields i := if i = 5 ∨ i = 6 then some [40] else none
  layouts ty := if ty = str then some (.record 5 .atom) else some .atom
  result _ := 0
  methods i := if i = intImpl then
      some (.receiver (.record owner (.request 11 (.var 0))))
    else some (.receiver (.app (.head slot) (.var 0)))
  references idx := if idx = 1 then some (display (list (list int))) else some (display (list str))

example : ValidDecls (exampleDecls 0 5) := by
  constructor
  · intro i mem
    change i ∈ demoImpls.impls at mem
    obtain ⟨impl, member, rfl⟩ := List.mem_map.mp mem
    have arity : impl.head.length = 1 := by
      simp only [goodImpls, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl
    simp [AssocHeadVars, AssocComplete, AssocDeclared, exampleDecls, str, Roles.Term.occurrences,
      argsOccurrences, arity]
  · exact fun _ => ⟨none, rfl⟩

private def invoke (id : Nat) : Program 1 Nat Nat :=
  .last (.field (.app (.head id) (.lit 8)) 40)

private def sent (δ : Decls 1 Nat Nat) : Option (Nat × Nat) :=
  match infer (α := Empty) δ [] [] (invoke 1) with
  | some result =>
    match eval Env.nil result.code with
    | .request mark arg _ => some (mark.key,arg)
    | _ => none
  | _ => none

#guard sent (exampleDecls 0 5) == some (11,8)
#guard (infer (α := Empty) (exampleDecls 0 5) [] [] (invoke 2)).isNone
#guard (infer (α := Empty) (exampleDecls 1 5) [] [] (invoke 1)).isNone
#guard (infer (α := Empty) (exampleDecls 0 6) [] [] (invoke 1)).isNone

end Checks

end Yulang.UnifiedInference.MethodInference
