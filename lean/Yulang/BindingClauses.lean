import Yulang.WithScope

/-! §6.3. Resolve a function's explicit where preamble against its
parameter binders. Keep all the client's existing dictionary slots,
including repeated ones. Only genuinely additional requirements need
a fresh slot, even if no expression in the body refers to them. -/
namespace Yulang.UnifiedInference.QualifiedExecution.BindingClauses

open DictionaryParameters
open Roles (Term Goal)
open RecursiveExecution (Program)
open FieldInference (Layout)

variable {n : Nat} {Key Atom α : Type}

inductive KeyArg where
  | unary
  | parameter (name : Nat)
  | fixed (head : Nat)

structure Demand where
  role : Nat
  receiver : Nat
  key : KeyArg

abbrev Binders := Nat → Option Nat

def arguments (vars : Binders) : KeyArg → Option (List Term)
  | .unary => some []
  | .parameter name => return [.var (← vars name)]
  | .fixed head => some [.app head []]

variable (δ : Decls n Key Atom) (vars : Binders)

def requirement (d : Demand) : Option Goal := do
  let i ← vars d.receiver
  let args ← arguments vars d.key
  if (δ.core.roles.roles d.role).arity = args.length + 1 then
    some ⟨d.role, .var i :: args⟩
  else none

theorem exact_requirement (d : Demand) (g : Goal) :
    requirement δ vars d = some g ↔
    ∃ i args, vars d.receiver = some i ∧ arguments vars d.key = some args ∧
      (δ.core.roles.roles d.role).arity = args.length + 1 ∧ g = ⟨d.role, .var i :: args⟩ := by
  unfold requirement
  constructor
  · intro h
    obtain ⟨i, hi, next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, ha, last⟩ := Option.bind_eq_some_iff.mp next
    split at last
    · exact ⟨i, args, hi, ha, by assumption, (Option.some.inj last).symm⟩
    · contradiction
  · rintro ⟨i, args, hi, ha, length, rfl⟩
    simp [hi, ha, length]

private theorem collected {ds : List Demand} {gs : List Goal}
    (ok : ds.mapM (requirement δ vars) = some gs) :
    (∀ d ∈ ds, ∃ g ∈ gs, requirement δ vars d = some g) ∧
    (∀ g ∈ gs, ∃ d ∈ ds, requirement δ vars d = some g) := by
  induction ds generalizing gs with
  | nil => simp at ok; subst gs; simp
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨g, hg, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact ⟨_, .head _, hg⟩
      obtain ⟨a, ha, h⟩ := (ih ht).1 x m
      exact ⟨a, .tail _ ha, h⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact ⟨_, .head _, hg⟩
      obtain ⟨a, ha, h⟩ := (ih ht).2 y m
      exact ⟨a, .tail _ ha, h⟩

def additional (old written : List Goal) : List Goal :=
  written.eraseDups.filter (fun g => decide (g ∉ old))

theorem union_exact (old written : List Goal) (g : Goal) :
    g ∈ old ++ additional old written ↔ g ∈ old ∨ g ∈ written := by
  by_cases h : g ∈ old <;> simp [additional, h]

/-- Keep the first depth slots (including the inferred dictionaries)
and move the lexical environment past the additional dictionaries. -/
def weaken (count depth : Nat) :=
  WithScope.resolve (n := n) (Key := Key) (Atom := Atom) (fun i => some (count + i)) depth

theorem index (count depth i : Nat) :
    weaken (n := n) (Key := Key) (Atom := Atom) count depth (.var i) =
      some (.var (if i < depth then i else i + count)) := by
  simp only [weaken, WithScope.resolve, Option.map_some]
  split
  · rfl
  · congr 2; omega

def block (count depth : Nat) : FieldInference.Program n Key Atom →
    Option (FieldInference.Program n Key Atom)
  | .last t => return .last (← weaken count depth t)
  | .bind t body => return .bind (← weaken count depth t) (← block count (depth+1) body)

def shift (count depth : Nat) : Program n Key Atom → Option (Program n Key Atom)
  | .finish body => return .finish (← block count depth body)
  | .group l rhs tail =>
    return .group l (← weaken count (depth+1) rhs) (← shift count (depth+1) tail)

variable [DecidableEq Key] (p : OperationPackets.Protocol Key Atom α)
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (ds : List Demand) (src : Source n Key Atom)

def elaborate : Option (Artifact δ Γ α) :=
  match ds.mapM (requirement δ vars) with
  | none => none
  | some written =>
    match shift (additional src.requires written).length src.requires.length src.body with
    | none => none
    | some body => infer δ p Γ ctx ⟨src.requires ++ additional src.requires written, body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : elaborate δ vars p Γ ctx ds src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧ RecursiveExecution.LinkedDecls δ.core ∧
    (∀ g, g ∈ out.requires ↔ g ∈ src.requires ∨ ∃ d ∈ ds, requirement δ vars d = some g) ∧
    (∀ g, Reachable δ σ out.requires g → Resolved δ σ g) ∧
    (∀ d ∈ ds, ∃ g, requirement δ vars d = some g ∧ Resolved δ σ (g.subst σ.nominal)) := by
  unfold elaborate at ok
  split at ok
  · contradiction
  rename_i written read
  split at ok
  · contradiction
  rename_i body _
  have checked := ok
  let qs := src.requires ++ additional src.requires written
  obtain ⟨safe, resolved, linked⟩ := QualifiedExecution.sound δ p Γ ctx ⟨qs, body⟩ out σ c env
    depth valid checked typed inputs
  have same : out.requires = qs := by
    unfold infer at checked
    obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    rfl
  obtain ⟨forward, back⟩ := collected δ vars read
  refine ⟨safe, linked, ?_, same.symm ▸ resolved, ?_⟩
  · intro g
    rw [same, union_exact]
    apply or_congr Iff.rfl
    constructor
    · exact back g
    · rintro ⟨d, hd, hg⟩
      obtain ⟨x, m, eq⟩ := forward d hd
      exact Option.some.inj (eq.symm.trans hg) ▸ m
  · intro d hd
    obtain ⟨g, m, hg⟩ := forward d hd
    exact ⟨g, hg, resolved _ (.root g ((union_exact _ _ _).mpr (.inr m)))⟩

end Yulang.UnifiedInference.QualifiedExecution.BindingClauses
