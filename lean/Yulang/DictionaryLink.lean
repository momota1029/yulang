import Yulang.DictionaryClosure

/-! Interpret qualified schemes at a caller. The assignment
contains types and rows, never a list of dependencies or code. The tail of the
size-sorted list is evaluated first. Paterson decrease makes every
child available, regardless of the supplied order. -/
namespace Yulang.UnifiedInference.DictionaryParameters

open Roles (Goal Impl candidates Matches AssocDerives argsSize)
open OperationalTyping (Env)
open RecursiveExecution (pureType)
open OperationPackets (Protocol)
open PartialEvaluation (Result Good)
open RecursiveEffects (Scheme)

variable {n : Nat} {Key Atom α : Type}
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

/-- A row projection can only read the results of the declared children.
It cannot feed back into the inputs used to select them. -/
def effects (i : Impl) (g : Goal) :=
  let θ := premises i g
  δ.effects i θ (fun j => σ.row (i.constraints[j].subst θ))

abbrev Schemes (n : Nat) (Key α : Type) :=
  Impl → Option (Scheme Key (Fin n) (Slots α))

def schemas (cat : Catalog δ α) : Schemes n Key α :=
  fun i => (cat i).map (·.body.scheme)

/-- Equations on the public outputs do not participate in head selection.
These constraints mention neither the execution of methods nor a supplied
dictionary. They include the formula generated for the selected body. -/
def Clause (methods : Schemes n Key α) (g : Goal) : Prop :=
  let d := δ.core.roles
  ∃ decl ∈ (scope δ σ).impls,
    Matches decl.impl g ∧
    (∀ j ∈ (scope δ σ).cores, Matches j g → j = decl.impl) ∧
    Roles.assocValue decl (d.roles g.role) g (d.result g.role) = some (σ.output g) ∧
    effects δ σ decl.impl g = σ.row g ∧
    ∃ formula, methods decl.impl = some formula ∧
      Instance formula (assign δ σ (premises decl.impl g)) (pureType (methodType δ σ g))

def Resolved (g : Goal) : Prop :=
  let d := δ.core.roles
  RoleConstraints.Resolves (scope δ σ).cores g ∧
  Roles.assocOf (scope δ σ) d.roles (decreasing δ σ) g (d.result g.role) = some (σ.output g) ∧
  (∀ v, AssocDerives (scope δ σ) d.roles g (d.result g.role) v → v = σ.output g) ∧
  ∃ i, candidates (scope δ σ).cores g = [i] ∧ effects δ σ i g = σ.row g

private theorem singleton {is : List Impl} {g : Goal} {i : Impl}
    (mem : i ∈ is) (hit : Matches i g) (only : ∀ j ∈ is, Matches j g → j = i) :
    candidates is g = [i] := by
  have present := Roles.mem_candidates.mpr ⟨mem, hit⟩
  have unique := Roles.candidates_nodup is g
  have all : ∀ j ∈ candidates is g, j = i := fun j m =>
    only j (Roles.mem_candidates.mp m).1 (Roles.mem_candidates.mp m).2
  generalize candidates is g = list at *
  cases list with
  | nil => cases present
  | cons j js =>
    have eq := all j (.head _)
    subst j
    cases js with
    | nil => rfl
    | cons x xs =>
      have same := all x (.tail _ (.head _))
      exact False.elim ((List.nodup_cons.mp unique).1 (same ▸ List.mem_cons_self))

/-- No missing evidence is interpreted as a cut in the evaluator. -/
def evaluate [DecidableEq Key] (cat : Catalog δ α) (k : Nat) (cache : Cache δ) (g : Goal) :
    Option (Result n Key Atom (layoutOf δ g.role).shape) :=
  match candidates (scope δ σ).cores g with
  | [i] =>
    match cat i with
    | none => none
    | some out =>
      if eq : out.body.layout = layoutOf δ g.role then
        (supply δ cache (premises i g) out.env i.constraints).map fun args =>
          cast (congrArg (fun l : FieldInference.Layout => Result n Key Atom l.shape) eq)
            (RecursiveExecution.run k args out.body.code)
      else none
  | _ => none

def build [DecidableEq Key] (cat : Catalog δ α) (k : Nat) : List Goal → Cache δ
  | [] => fun _ => none
  | g :: gs =>
    let rest := build cat k gs
    let entry := evaluate δ σ cat k rest g
    fun q => if eq : g = q then eq ▸ entry else rest q

def before (a b : Goal) : Bool := decide (argsSize b.args ≤ argsSize a.args)

variable (p : Protocol Key Atom α) [DecidableEq Key]

variable (frame : MethodFrame n p)

private theorem step {cat : Catalog δ α}
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (valid : ValidDecls δ)
    (k : Nat) (cache : Cache δ) (g : Goal) (clause : Clause δ σ (schemas δ cat) g)
    (earlier : ∀ c ∈ children δ σ g,
      Ready δ σ p cache c ∧ Resolved δ σ c) :
    (∃ v, evaluate δ σ cat k cache g = some v ∧
      Good (p.eval σ.outer) (pureType (methodType δ σ g)) v) ∧ Resolved δ σ g := by
  obtain ⟨i, mem, hit, only, assoc, row, formula, declared, typed⟩ := clause
  have member : i.impl ∈ (scope δ σ).cores := List.mem_map.mpr ⟨i, mem, rfl⟩
  have unique := singleton member hit only
  have sub (q) (h : q ∈ i.impl.constraints) :=
    earlier (q.subst (premises i.impl g)) (by
      unfold children
      rw [unique]
      exact List.mem_map_of_mem h)
  constructor
  · obtain ⟨src, out, found, _, checked, layout⟩ := preparedUsing δ p frame ok _ (available δ σ member)
    unfold schemas at declared
    rw [found] at declared
    cases Option.some.inj declared
    have same := layout.trans (congrArg (layoutOf δ) hit.1)
    have support := frame.valid σ.outer (assign δ σ (premises i.impl g) ∘ Sum.inr) rfl
    obtain ⟨args, supplied, inputs⟩ :=
      supply_valid (Γ := frame.layouts) (ctx := frame.ctx) (env := frame.env)
        δ σ p cache _ support i.impl.constraints (fun q h => (sub q h).1)
    have good := RecursiveExecution.validUsing _ _ _ _ _ _ _ _ _ _ args k checked typed inputs
    rw [protocol_eq] at good
    unfold evaluate
    rw [unique]
    simp only [found, dite_eq_left same, supplied, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    exact (show ∀ l (e : out.layout = l),
      Good (p.eval σ.outer) (pureType (methodType δ σ g))
        (cast (congrArg (fun a : FieldInference.Layout => Result n Key Atom a.shape) e)
          (RecursiveExecution.run k args out.code)) from by
            intro l e; cases e; exact good) _ same
  · let d := δ.core.roles
    have resolved : Roles.resolve (scope δ σ).cores (decreasing δ σ) g = .resolved :=
      (Roles.resolve_resolved_iff _ _ _).mpr ⟨i.impl, unique, fun q h =>
        (RoleConstraints.resolve_exact _ _ _).mpr (sub q h).2.1⟩
    have eq := (Roles.assoc_independent_of_constraints _ d.roles _ _ (d.result g.role)
      resolved i mem unique).trans assoc
    exact ⟨(RoleConstraints.resolve_exact _ _ _).mp resolved, eq, fun v h =>
      Option.some.inj ((Roles.assoc_derivation_agrees _ _ _ (scope_valid δ σ valid)
        _ _ resolved h).symm.trans eq), i.impl, unique, row⟩

private theorem build_valid {cat : Catalog δ α}
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (valid : ValidDecls δ)
    (k : Nat) (gs : List Goal)
    (ordered : gs.Pairwise (fun a b => before a b = true))
    (closed : Closed δ σ gs)
    (clauses : ∀ g ∈ gs, Clause δ σ (schemas δ cat) g) :
    ∀ g ∈ gs, Ready δ σ p (build δ σ cat k gs) g ∧ Resolved δ σ g := by
  induction gs with
  | nil => intro _ h; cases h
  | cons g gs ih =>
    obtain ⟨larger, sorted⟩ := List.pairwise_cons.mp ordered
    have earlier (q) (m : q ∈ g :: gs) (le : argsSize q.args ≤ argsSize g.args)
        (c) (h : c ∈ children δ σ q) : c ∈ gs := by
      have lt := Nat.lt_of_lt_of_le (smaller δ σ q c h) le
      have ne : c ≠ g := by intro he; subst c; exact Nat.lt_irrefl _ lt
      exact (List.mem_cons.mp (closed q m c h)).resolve_left ne
    have rest := ih sorted
      (fun q h => earlier q (.tail _ h) (of_decide_eq_true (larger q h)))
      (fun q h => clauses q (.tail _ h))
    intro q h
    by_cases eq : g = q
    · subst q
      obtain ⟨⟨v, found, good⟩, resolved⟩ :=
        step δ σ p frame ok valid k (build δ σ cat k gs) g (clauses g (.head _))
          (fun c m => rest c (earlier g (.head _) (Nat.le_refl _) c m))
      exact ⟨⟨v, by simp [build, found], good⟩, resolved⟩
    · obtain ⟨⟨v, found, good⟩, resolved⟩ := rest q ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
      exact ⟨⟨v, by simp [build, eq, found], good⟩, resolved⟩

def instantiate (roots : List Goal) (cat : Catalog δ α) (k : Nat) : Cache δ :=
  build δ σ cat k ((closure δ σ roots).mergeSort before)

theorem linkedUsing {cat : Catalog δ α} {roots : List Goal}
    (ok : prepareUsing δ p frame δ.library.cores = some cat) (valid : ValidDecls δ)
    (clauses : ∀ g, Reachable δ σ roots g → Clause δ σ (schemas δ cat) g) (k : Nat) :
    ∀ g, Reachable δ σ roots g → Ready δ σ p (instantiate δ σ roots cat k) g ∧ Resolved δ σ g := by
  have order := List.pairwise_mergeSort (le := before)
    (by simp only [before, decide_eq_true_eq]; intro a b c h e; exact Nat.le_trans e h)
    (by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _)
    (closure δ σ roots)
  intro g h
  apply build_valid δ σ p frame ok valid k _ order
  · intro q m c child
    exact List.mem_mergeSort.mpr (closure_closed δ σ roots q (List.mem_mergeSort.mp m) c child)
  · exact fun q m => clauses q ((closure_exact δ σ roots q).mp (List.mem_mergeSort.mp m))
  · exact List.mem_mergeSort.mpr ((closure_exact δ σ roots g).mpr h)

theorem linked {cat : Catalog δ α} {roots : List Goal}
    (ok : prepare δ p δ.library.cores = some cat) (valid : ValidDecls δ)
    (clauses : ∀ g, Reachable δ σ roots g → Clause δ σ (schemas δ cat) g) (k : Nat) :
    ∀ g, Reachable δ σ roots g → Ready δ σ p (instantiate δ σ roots cat k) g ∧ Resolved δ σ g :=
  linkedUsing δ σ p bare ok valid clauses k

end Yulang.UnifiedInference.DictionaryParameters
