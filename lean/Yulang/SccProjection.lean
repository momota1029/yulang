import Yulang.RecursiveExecution
import Std.Data.HashSet.Lemmas

/-! Certificate for the value and row inclusion graphs read by generalization.
The input and output graphs come from rows/graph/project.rs. No partition,
dependency order, choice of representative or absence of cycles is assumed. -/
namespace Yulang.UnifiedInference.SccProjection

abbrev Graph := Array (List Nat)
abbrev Seen := Std.HashSet Nat

def next (g : Graph) (i : Nat) : List Nat := g[i]?.getD []

inductive Path (g : Graph) (s : Nat) : Nat → Prop where
  | start : Path g s s
  | step : Path g s i → j ∈ next g i → Path g s j

variable {g : Graph} {s i j : Nat} {seen out : Seen} {todo : List Nat}

private def walk (g : Graph) : Nat → Seen → List Nat → Option Seen
  | _, seen, [] => some seen
  | 0, _, _ :: _ => none
  | fuel+1, seen, i :: rest =>
    if i ∈ seen then walk g fuel seen rest
    else walk g fuel (seen.insert i) (next g i ++ rest)

private structure Pending (g : Graph) (s : Nat) (seen : Seen) (todo : List Nat) : Prop where
  start : s ∈ seen ∨ s ∈ todo
  reached : ∀ k, k ∈ seen ∨ k ∈ todo → Path g s k
  queued : ∀ i, i ∈ seen → ∀ k ∈ next g i, k ∈ seen ∨ k ∈ todo

private theorem Pending.done (h : Pending g s seen []) : ∀ k, k ∈ seen ↔ Path g s k := by
  intro k
  refine ⟨fun mem => h.reached k (.inl mem), ?_⟩
  intro p
  induction p with
  | start => simpa using h.start
  | step _ e ih => simpa using h.queued _ ih _ e

private theorem Pending.skip (h : Pending g s seen (i :: todo)) (hit : i ∈ seen) :
    Pending g s seen todo := by
  have keep (k : Nat) : (k ∈ seen ∨ k ∈ i :: todo) ↔ (k ∈ seen ∨ k ∈ todo) := by
    by_cases eq : k = i
    · simp [eq, hit]
    · simp [eq]
  exact ⟨(keep s).mp h.start, fun k m => h.reached k ((keep k).mpr m),
    fun a ha k hk => (keep k).mp (h.queued a ha k hk)⟩

private theorem Pending.visit (h : Pending g s seen (i :: todo)) :
    Pending g s (seen.insert i) (next g i ++ todo) := by
  have keep (k : Nat) (m : k ∈ seen ∨ k ∈ i :: todo) :
      k ∈ seen.insert i ∨ k ∈ next g i ++ todo := by
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append]
    rcases m with mem | mem
    · exact .inl (.inr mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.inl rfl)
      · exact .inr (.inr mem)
  refine ⟨keep _ h.start, ?_, ?_⟩
  · intro k m
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append] at m
    rcases m with (rfl | mem) | (edge | mem)
    · exact h.reached _ (.inr (.head _))
    · exact h.reached _ (.inl mem)
    · exact .step (h.reached _ (.inr (.head _))) edge
    · exact h.reached _ (.inr (.tail _ mem))
  · intro a mem k edge
    simp only [Std.HashSet.mem_insert, beq_iff_eq] at mem
    rcases mem with rfl | mem
    · exact .inr (List.mem_append.mpr (.inl edge))
    · exact keep k (h.queued a mem k edge)

private theorem walk_exact (fuel : Nat) (h : Pending g s seen todo)
    (ok : walk g fuel seen todo = some out) : ∀ k, k ∈ out ↔ Path g s k := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil => cases Option.some.inj ok; exact h.done
    | cons => contradiction
  | succ fuel ih =>
    cases todo with
    | nil => cases Option.some.inj ok; exact h.done
    | cons i rest =>
      rw [walk] at ok
      split at ok
      · next hit => exact ih (h.skip hit) ok
      · exact ih h.visit ok

/-- Each adjacency list is queued at most once. Any incomplete traversal
rejects the certificate, including an exhausted budget. -/
def search (g : Graph) (s : Nat) : Option Seen :=
  walk g (g.foldl (fun n xs => n + xs.length) 1) ∅ [s]

theorem search_exact (ok : search g s = some out) : ∀ k, k ∈ out ↔ Path g s k := by
  apply walk_exact _ (seen := ∅) (todo := [s]) _ ok
  refine ⟨.inr (.head _), ?_, ?_⟩
  · intro k m
    have eq : k = s := by simpa using m
    exact eq.symm ▸ Path.start
  · intro k m; exact (Std.HashSet.not_mem_empty m).elim


structure Trace where
  before : Graph
  seeds : List Nat
  roots : Array Nat
  after : Graph

namespace Trace

variable (t : Trace)

def root (i : Nat) := t.roots[i]?.getD i

/-- Rust stores predecessors, so search from the output back to all
possible origins. Never merge the identities of two seeds in the same SCC. -/
def supports (compact : Bool) (i : Nat) : Option (List Nat) := do
  let read := if compact then t.root else id
  let seen ← search (if compact then t.after else t.before) (read i)
  return t.seeds.filter fun s => seen.contains (read s)

def accepts : Bool :=
  let valid := fun j => decide (j < t.before.size)
  t.after.size == t.before.size && t.roots.size == t.before.size &&
    t.roots.all valid && t.seeds.all valid &&
    t.before.all (fun xs => xs.all valid) && t.after.all (fun xs => xs.all valid) &&
    (List.range t.before.size).all fun i =>
      match t.supports false i, t.supports true i with
      | some a, some b => a == b
      | _, _ => false

theorem identical (ok : t.accepts) (i : Fin t.before.size) :
    ∃ xs, t.supports false i = some xs ∧ t.supports true i = some xs := by
  unfold accepts at ok
  simp only [Bool.and_eq_true] at ok
  have at_i := List.all_eq_true.mp ok.2 i.val (List.mem_range.mpr i.isLt)
  cases e : t.supports false i <;> cases f : t.supports true i <;>
    simp [e, f] at at_i
  exact ⟨_, rfl, by rw [at_i]⟩

theorem supports_exact (compact : Bool) (i : Nat) {xs : List Nat}
    (ok : t.supports compact i = some xs) (s : Nat) :
    s ∈ xs ↔ s ∈ t.seeds ∧
      if compact then Path t.after (t.root i) (t.root s) else Path t.before i s := by
  unfold supports at ok
  obtain ⟨seen, done, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  cases compact <;> simp only [List.mem_filter, Std.HashSet.contains_iff_mem, search_exact done]
    <;> rfl

theorem paths (ok : t.accepts) (i : Fin t.before.size) (s : Nat) (active : s ∈ t.seeds) :
    Path t.before i s ↔ Path t.after (t.root i) (t.root s) := by
  obtain ⟨xs, h, k⟩ := t.identical ok i
  simpa only [active, true_and, Bool.false_eq_true, ↓reduceIte] using
    (t.supports_exact false i h s).symm.trans (t.supports_exact true i k s)

/-- Least solution of the original inclusion constraints at every port,
for arbitrary sets of facts. At a row port the facts are signed occurrences. -/
def least {A : Type} (input : Nat → A → Prop) (i : Nat) (a : A) :=
  ∃ s ∈ t.seeds, Path t.before i s ∧ input s a

def Closed {A : Type} (input solution : Nat → A → Prop) : Prop :=
  (∀ s ∈ t.seeds, ∀ a, input s a → solution s a) ∧
  ∀ i j, j ∈ next t.before i → ∀ a, solution j a → solution i a

theorem least_exact {A : Type} (input : Nat → A → Prop) :
    t.Closed input (t.least input) ∧
      ∀ sol, t.Closed input sol → ∀ i a, t.least input i a → sol i a := by
  constructor
  · refine ⟨fun i seed a h => ⟨i, seed, .start, h⟩, ?_⟩
    rintro i j edge a ⟨s, seed, p, value⟩
    refine ⟨s, seed, ?_, value⟩
    clear seed value
    induction p with
    | start => exact .step .start edge
    | step _ e ih => exact .step ih e
  · rintro sol h i a ⟨s, seed, p, value⟩
    suffices ∀ b, sol s b → sol i b from this a (h.1 s seed a value)
    clear seed value
    induction p with
    | start => exact fun _ => id
    | step _ e ih => exact fun b hb => ih b (h.2 _ _ e b hb)

theorem compact_least {A : Type} (ok : t.accepts) (i : Fin t.before.size)
    (input : Nat → A → Prop) (a : A) :
    (∃ s ∈ t.seeds, Path t.after (t.root i) (t.root s) ∧ input s a) ↔ t.least input i a := by
  unfold least
  apply exists_congr
  intro s
  by_cases active : s ∈ t.seeds
  · rw [t.paths ok i s active]
  · simp [active]

end Trace

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)
open OperationalTyping (Env)
open FieldInference (Layout shapes)
open RecursiveExecution (Program Ctx Artifact Decls LinkedDecls)
open OperationPackets (Protocol)

variable {n : Nat} {Key Atom α : Type}

/-- Preserve the original seed order for lower joins, including duplicate
types. The signed row is an arbitrary set at each input. -/
structure Ports (α : Type) where
  values : Trace
  rows : Trace
  valueAt : α → Fin values.before.size
  rowAt : α → Fin rows.before.size

def Ports.eval (p : Ports α) (compact : Bool) (v : Nat → CoreType n Key)
    (r : Nat → SetRow n Key) (a : α) : CoreComp n Key :=
  let lower := ((p.values.supports compact (p.valueAt a)).getD []).foldr
    (fun i k => StructuralBase.Ty.union (v i) k) StructuralBase.Ty.bottom
  let seeds := (p.rows.supports compact (p.rowAt a)).getD []
  (lower, fun mark => ∃ s ∈ seeds, r s mark)

theorem Ports.equal (p : Ports α) (ok : p.values.accepts ∧ p.rows.accepts)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    p.eval true v r = p.eval false v r := by
  funext a
  obtain ⟨_, h, k⟩ := p.values.identical ok.1 (p.valueAt a)
  obtain ⟨_, l, m⟩ := p.rows.identical ok.2 (p.rowAt a)
  simp only [eval, h, k, l, m]

theorem scheme_iff (p : Ports α) (ok : p.values.accepts ∧ p.rows.accepts)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key)
    (scheme : RecursiveEffects.Scheme Key (Fin n) α) (c : CoreComp n Key) :
    Instance scheme (p.eval true v r) c ↔ Instance scheme (p.eval false v r) c := by
  rw [p.equal ok]

/-- Read the environment on the original ports and the instance on
the contracted ones. No premise about the meaning of the Rust SCCs. -/
theorem sound [DecidableEq Key] (p : Ports α) (δ : Decls n Key Atom)
    (ops : Protocol Key Atom α) (Γ : List Layout) (ctx : Ctx n Key α)
    (src : Program n Key Atom) (out : Artifact n Key Atom Γ α)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) (c : CoreComp n Key)
    (env : Env (PartialEvaluation.Result n Key Atom) (shapes Γ)) (depth : Nat)
    (decls : CompanionInference.ValidDecls δ)
    (checked : p.values.accepts ∧ p.rows.accepts)
    (ok : RecursiveExecution.infer δ ops Γ ctx src = some out)
    (typed : Instance out.scheme (p.eval true v r) c)
    (inputs : RecursiveExecution.EnvRel (ops.eval (p.eval false v r)) ctx (p.eval false v r) env) :
    RecursiveExecution.SafePrefix (ops.eval (p.eval false v r)) c depth
      (fun k => RecursiveExecution.run k env out.code) ∧ LinkedDecls δ :=
  RecursiveExecution.sound δ ops Γ ctx src out _ c env depth decls ok
    ((scheme_iff p checked v r _ c).mp typed) inputs

end Yulang.UnifiedInference.SccProjection
