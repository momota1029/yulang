import Yulang.InlineTree

/-! Adjacent text tokens (including physical newlines) form one leaf.
Expression boundaries stay observable. Empty quotations have one text leaf. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InlineTree.Quoted

variable {X : Type}

abbrev Piece (X : Type) := String ⊕ X

def flush : Option String → List (Piece X) → List (Piece X)
  | none, xs => xs
  | some s, xs => .inl s :: xs

def collect : Option String → List (Piece X) → List (Piece X)
  | pending, [] => flush pending []
  | pending, .inl s :: tail => collect (some (pending.getD "" ++ s)) tail
  | pending, .inr x :: tail => flush pending (.inr x :: collect none tail)

def items : List (Piece X) → List (Piece X)
  | [] => [.inl ""]
  | x :: tail => collect none (x :: tail)

def embedded : Piece X → Option X
  | .inl _ => none
  | .inr x => some x

theorem collect_order (xs : List (Piece X)) (pending : Option String) :
    (collect pending xs).filterMap embedded = xs.filterMap embedded := by
  induction xs generalizing pending with
  | nil => cases pending <;> rfl
  | cons x xs ih =>
    cases x with
    | inl => rw [collect, ih]; rfl
    | inr x => cases pending <;> exact congrArg (List.cons x) (ih none)

theorem order (xs : List (Piece X)) :
    (leaves (balance (items xs))).filterMap embedded = xs.filterMap embedded := by
  rw [leaves_balance]
  cases xs with
  | nil => rfl
  | cons => exact collect_order _ none

theorem empty (join : Piece X) :
    leaves (plan join (balance (items []))) = [.inl ""] := by
  simp [items, balance, plan, leaves]

theorem adjacent (a b : String) (tail : List (Piece X)) :
    items (.inl a :: .inl b :: tail) = items (.inl (a ++ b) :: tail) := by
  simp [items, collect]

/- Each frame holds the ordered sibling runs on either side of the
edited child, nearest parent first. No associativity of join is needed. -/
abbrev Path (X : Type) := List (List (List (Piece X)) × List (List (Piece X)))

def rebuild : Path X → List (Piece X) → List (Piece X)
  | [], xs => xs
  | (ls, rs) :: rest, xs => rebuild rest (ls.flatten ++ xs ++ rs.flatten)

def position : Path X → Nat
  | [] => 0
  | (ls, _) :: rest => position rest + ls.flatten.length

theorem rebuild_set (p : Path X) (xs : List (Piece X)) (i : Nat)
    (h : i < xs.length) (y : Piece X) :
    rebuild p (xs.set i y) = (rebuild p xs).set (position p + i) y := by
  induction p generalizing i xs with
  | nil => simp [rebuild, position]
  | cons lr rest ih =>
    obtain ⟨ls, rs⟩ := lr
    rw [rebuild, rebuild, position, Nat.add_assoc, ← ih _ _ (by simp; omega)]
    rw [List.set_append_left _ _ (by simp; omega),
        List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]

theorem edit_plan (p : Path X) (x y : String) (join : Piece X) :
    plan join (balance (items (rebuild p [.inl y]))) =
      plan join (balance (items ((rebuild p [.inl x]).set (position p) (.inl y)))) := by
  have h := rebuild_set p [.inl x] 0 (by simp) (.inl y)
  simpa using congrArg (fun xs => plan join (balance (items xs))) h

open DictionaryParameters
open Roles (Goal Term)
open RecursiveRows (algebra)

variable {n : Nat} {Key Atom α : Type} (format : Term) (join : Nat)
    (xs : List (Item n Key α))

/-- The rendered children are ordinary arguments, not dictionary keys. -/
def demands : List Goal :=
  xs.map (request format) ++ if 1 < xs.length then [⟨join, [format]⟩] else []

def calls : Tree Goal :=
  plan ⟨join, [format]⟩ (balance (xs.map (request format)))

/- Text bytes are required by evaluation. For typing, a text run
contributes the same request regardless of the string. Retain every
embedding, including its row, at the original place in the sequence. -/
private theorem collect_shape (a b : List (Piece X))
    (same : a.map embedded = b.map embedded) (u v : Option String)
    (pending : u.isSome = v.isSome) :
    (collect u a).map embedded = (collect v b).map embedded := by
  induction a generalizing b u v with
  | nil =>
    cases b with
    | nil => cases u <;> cases v <;> simp_all [collect, flush, embedded]
    | cons => simp at same
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨eq, rest⟩ := List.cons.inj same
      cases x <;> cases y <;> simp [embedded] at eq
      · exact ih ys rest _ _ rfl
      · subst_vars
        have tail := ih ys rest none none rfl
        cases u <;> cases v <;> simp_all [collect, flush, embedded]

def inputs (p : Path X) (text : X) (s : String) : List X :=
  ((items (rebuild p [.inl s])).map embedded).map (fun x => x.getD text)

theorem edit_inputs (p : Path X) (text : X) (x y : String) :
    inputs p text x = inputs p text y := by
  have lift (a b : List (Piece X)) (h : a.map embedded = b.map embedded) :
      (rebuild p a).map embedded = (rebuild p b).map embedded := by
    induction p generalizing a b with
    | nil => exact h
    | cons lr rest ih =>
      obtain ⟨l, r⟩ := lr
      apply ih
      simp [h]
  have same := lift [.inl x] [.inl y] (by rfl)
  unfold inputs
  generalize rebuild p [.inl x] = a at *
  generalize rebuild p [.inl y] = b at *
  cases a <;> cases b
  · rfl
  · simp at same
  · simp at same
  · simp only [items, collect_shape _ _ same none none rfl]

theorem edit_inference (p : Path (Item n Key α)) (text : Item n Key α) (x y : String) :
    demands format join (inputs p text x) = demands format join (inputs p text y) ∧
    row format (balance (inputs p text x)) = row format (balance (inputs p text y)) := by
  rw [edit_inputs p text x y]
  exact ⟨rfl, rfl⟩

theorem demands_exact (g : Goal) :
    g ∈ leaves (calls format join xs) ↔ g ∈ demands format join xs := by
  unfold calls demands
  rw [plan_mem, leaves_balance, branches_balance, List.length_map, List.mem_append]
  rw [show xs.length - 1 > 0 ↔ 1 < xs.length by omega]
  split <;> simp_all <;> omega

variable (σ : Assignment n Key α)

/-- Collecting the branch demand once preserves the method contribution
at every signed occurrence, including occurrences under protection. -/
theorem rows_exact (o : Directed.Occurrence n Key) :
    (∃ g ∈ leaves (calls format join xs), σ.row (g.subst σ.nominal) o) ↔
      ∃ g ∈ demands format join xs, σ.row (g.subst σ.nominal) o := by
  simp only [demands_exact]

theorem sound [DecidableEq Key] (r : ReceiverOutputs.Registry) (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (a : ReceiverOutputs.Projection)
    (proj : ∀ g ∈ demands format join xs, r.projection g.role = some a)
    (out : Artifact δ Γ α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : ReceiverOutputs.infer r δ p Γ ctx ⟨demands format join xs, body⟩ = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ g ∈ leaves (calls format join xs), let goal := g.subst σ.nominal
      ReceiverOutputs.lookup r δ a (format.subst σ.nominal) = some (σ.output goal) ∧
      ∃ i, Roles.candidates (scope δ σ).cores goal = [i] ∧ effects δ σ i goal = σ.row goal := by
  obtain ⟨safe, _, outputs⟩ := ReceiverOutputs.sound r δ p Γ ctx _ out σ c env depth valid ok typed inputs
  refine ⟨safe, ?_⟩
  intro g called
  have mem := (demands_exact format join xs g).mp called
  have root : Reachable δ σ (demands format join xs) (g.subst σ.nominal) := .root _ mem
  obtain ⟨f, _, args, _, eq⟩ := outputs _ root a (proj g mem)
  constructor
  · unfold demands at mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
      simp [request, Roles.Goal.subst, Roles.substArgs] at args
      rw [args.1]
      exact eq
    · split at right
      · obtain rfl := List.mem_singleton.mp right
        simp [Roles.Goal.subst, Roles.substArgs] at args
        rw [args.1]
        exact eq
      · contradiction
  · unfold ReceiverOutputs.infer at ok
    split at ok
    · exact (resolved_at δ p Γ ctx _ out σ c valid ok typed _ root).2.2.2
    · contradiction

/- The index is in the ordered vector of requests, before the final
join requirement. The single shared text requirement, when present, is
a separate entry. Do not reuse any answer for a changed dictionary key. -/
theorem replace_demand (i : Nat) (h : i < xs.length) (y : Item n Key α) :
    (demands format join xs).set i (request format y) =
      demands format join (xs.set i y) := by
  unfold demands
  rw [List.set_append_left _ _ (by simpa using h), List.length_set, List.map_set]

theorem replace_rows (i : Nat) (h : i < xs.length) (y : Item n Key α)
    (o : Directed.Occurrence n Key) :
    (∃ g ∈ leaves (calls format join (xs.set i y)), σ.row (g.subst σ.nominal) o) ↔
      ∃ g ∈ (demands format join xs).set i (request format y), σ.row (g.subst σ.nominal) o := by
  rw [replace_demand format join xs i h y, rows_exact]

/-- Check the changed program with the patched requests, even when the new
key has a different effect row. The old instance is not a premise. -/
theorem replace_sound [DecidableEq Key] (i : Nat) (h : i < xs.length) (y : Item n Key α)
    (r : ReceiverOutputs.Registry) (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (a : ReceiverOutputs.Projection)
    (proj : ∀ g ∈ (demands format join xs).set i (request format y),
      r.projection g.role = some a)
    (out : Artifact δ Γ α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : ReceiverOutputs.infer r δ p Γ ctx
      ⟨(demands format join xs).set i (request format y), body⟩ = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ g ∈ leaves (calls format join (xs.set i y)), let goal := g.subst σ.nominal
      ReceiverOutputs.lookup r δ a (format.subst σ.nominal) = some (σ.output goal) ∧
      ∃ j, Roles.candidates (scope δ σ).cores goal = [j] ∧ effects δ σ j goal = σ.row goal := by
  rw [replace_demand format join xs i h y] at proj ok
  exact sound format join _ σ r δ p Γ ctx body a proj out c env depth valid ok typed inputs

/- The source graph allocates one port for the first text leaf and
one for each embedding. Its indices do not count UTF-8 bytes. -/
def slots (text : X) : Bool → List (Piece X) → List X
  | _, [] => []
  | seen, .inl _ :: tail =>
      if seen then slots text true tail else text :: slots text true tail
  | seen, .inr x :: tail => x :: slots text seen tail

def rank : Bool → List (Piece X) → Nat
  | _, [] => 0
  | seen, .inl _ :: tail => if seen then rank true tail else rank true tail + 1
  | seen, .inr _ :: tail => rank seen tail + 1

theorem slot_edit (text x y : X) (pre post : List (Piece X)) (seen : Bool) :
    let old := slots text seen (pre ++ .inr x :: post)
    rank seen pre < old.length ∧
    old.set (rank seen pre) y = slots text seen (pre ++ .inr y :: post) := by
  induction pre generalizing seen with
  | nil => simp [rank, slots]
  | cons h t ih =>
    cases h <;> cases seen <;> simp [slots, rank, (ih true).1, (ih true).2,
      (ih false).1, (ih false).2]

theorem slot_demand (text x y : Item n Key α) (pre post : List (Piece (Item n Key α))) :
    (demands format join (slots text false (pre ++ .inr x :: post))).set
      (rank false pre) (request format y) =
    demands format join (slots text false (pre ++ .inr y :: post)) := by
  obtain ⟨bound, edit⟩ := slot_edit text x y pre post false
  rw [replace_demand _ _ _ _ bound, edit]

private theorem slot_mem (text z : X) (ps : List (Piece X)) (seen : Bool) :
    (z ∈ slots text seen ps ∨ (seen = true ∧ z = text)) ↔
    (z ∈ ps.map (fun p => (embedded p).getD text) ∨ (seen = true ∧ z = text)) := by
  induction ps generalizing seen with
  | nil => simp [slots]
  | cons h t ih =>
    have yes := ih true
    have no := ih false
    cases h <;> cases seen <;> simp [slots, embedded] at * <;> grind

/- An edit has at least one embedding. If any text remains, it
contributes one additional port even when it has the same type. -/
private theorem slot_join (text : X) (ps : List (Piece X)) (x : X) (hx : Sum.inr x ∈ ps)
    (seen : Bool) :
    (1 < (slots text seen ps).length + seen.toNat ↔ 1 < ps.length + seen.toNat) := by
  induction ps generalizing seen with
  | nil => simp at hx
  | cons h t ih =>
    cases h with
    | inl s =>
      simp at hx
      have next := ih hx true
      have nonempty : 0 < t.length := List.length_pos_of_mem hx
      cases seen <;> simp [slots] at * <;> omega
    | inr v =>
      cases seen <;> cases t with
      | nil => simp [slots]
      | cons p l => cases p <;> simp [slots]

theorem slot_exact (text x : Item n Key α) (ps : List (Piece (Item n Key α)))
    (hx : Sum.inr x ∈ ps) (g : Goal) :
    g ∈ leaves (calls format join (ps.map (fun p => (embedded p).getD text))) ↔
    g ∈ demands format join (slots text false ps) := by
  have mem (z) := slot_mem text z ps false
  simp only [Bool.false_eq_true, false_and, or_false] at mem
  have same := slot_join text ps x hx false
  simp only [Bool.toNat_false, Nat.add_zero] at same
  rw [demands_exact]
  simp only [demands, List.length_map, same, List.mem_append, List.mem_map, mem]

theorem slot_rows (text x : Item n Key α) (ps : List (Piece (Item n Key α)))
    (hx : Sum.inr x ∈ ps) (o : Directed.Occurrence n Key) :
    (∃ g ∈ leaves (calls format join (ps.map (fun p => (embedded p).getD text))),
      σ.row (g.subst σ.nominal) o) ↔
    ∃ g ∈ demands format join (slots text false ps), σ.row (g.subst σ.nominal) o := by
  simp only [slot_exact format join text x ps hx]

/-- One edit to a compressed vector certifies every method in the full
rendering plan. Repeated uses still occur in the new execution body. -/
theorem slot_sound [DecidableEq Key] (text x y : Item n Key α)
    (pre post : List (Piece (Item n Key α)))
    (r : ReceiverOutputs.Registry) (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (a : ReceiverOutputs.Projection)
    (proj : ∀ g ∈ (demands format join (slots text false (pre ++ .inr x :: post))).set
      (rank false pre) (request format y), r.projection g.role = some a)
    (out : Artifact δ Γ α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : ReceiverOutputs.infer r δ p Γ ctx
      ⟨(demands format join (slots text false (pre ++ .inr x :: post))).set
        (rank false pre) (request format y), body⟩ = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ g ∈ leaves (calls format join
      ((pre ++ .inr y :: post).map (fun q => (embedded q).getD text))),
      let goal := g.subst σ.nominal
      ReceiverOutputs.lookup r δ a (format.subst σ.nominal) = some (σ.output goal) ∧
      ∃ j, Roles.candidates (scope δ σ).cores goal = [j] ∧ effects δ σ j goal = σ.row goal := by
  rw [slot_demand format join text x y pre post] at proj ok
  obtain ⟨safe, resolved⟩ := sound format join _ σ r δ p Γ ctx body a proj out c env depth
    valid ok typed inputs
  refine ⟨safe, fun g hg => resolved g ?_⟩
  rw [demands_exact]
  exact (slot_exact format join text y (pre ++ .inr y :: post) (by simp) g).mp hg

end Yulang.UnifiedInference.QualifiedExecution.InlineTree.Quoted
