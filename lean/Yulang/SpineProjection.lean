import Yulang.DirectArrow

/-!
# Contracting a directly consumed curried spine

Stage zero is the innermost consumed arrow. Its output is a retained port,
possibly a function. Every other output points to the preceding declaration.
Only the k defining equations have private names. The retained relation may
share inputs, rows and the escaping result in any way.
-/
namespace Yulang.SpineProjection

open UnifiedInference
open UnifiedInference.DirectArrow (Ports)
open Inference (Model)

variable {ι : Type u} {κ : Type v} {k : Nat}

structure Spine (ι : Type u) (κ : Type v) (k : Nat) where
  input : Fin k → ι
  latent : Fin k → κ
  result : ι

variable (p : Spine ι κ k)

/-- The suffix of n stages starts here, including n = 0. -/
def start : (n : Nat) → n ≤ k → ι ⊕ Fin k
  | 0, _ => .inl p.result
  | n+1, h => .inr ⟨n,h⟩

def stage (j : Fin k) : Ports (ι ⊕ Fin k) κ :=
  ⟨.inl (p.input j), start p j.val (Nat.le_of_lt j.isLt), p.latent j⟩

def restrict {α : Type w} (u : ι ⊕ Fin k → α) : ι → α := fun i => u (.inl i)

section Projection
variable (M : Model) (e : Fin k → M.Row) (R : (ι → M.Ty) → (κ → M.Row) → Prop)
  (v : ι → M.Ty) (r : κ → M.Row)

def resultType : (n : Nat) → n ≤ k → M.Ty
  | 0, _ => v p.result
  | n+1, h => M.arrow (v (p.input ⟨n,h⟩)) (e ⟨n,h⟩)
      (resultType n (Nat.le_of_lt h)) (r (p.latent ⟨n,h⟩))

def extend : ι ⊕ Fin k → M.Ty
  | .inl i => v i
  | .inr j => resultType p M e v r (j.val + 1) j.isLt

def Expanded (u : ι ⊕ Fin k → M.Ty) : Prop :=
  R (restrict u) r ∧ ∀ j, u (.inr j) = DirectArrow.root M (stage p j) (e j) u r

@[simp] theorem restrict_extend : restrict (extend p M e v r) = v := rfl

theorem extend_start (n : Nat) (h : n ≤ k) :
    extend p M e v r (start p n h) = resultType p M e v r n h := by
  cases n <;> rfl

theorem extend_iff : Expanded p M e R r (extend p M e v r) ↔ R v r := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
  simp only [DirectArrow.root, stage, extend_start]
  rfl

theorem start_eq {u : ι ⊕ Fin k → M.Ty} (hu : Expanded p M e R r u)
    (n : Nat) (h : n ≤ k) :
    u (start p n h) = resultType p M e (restrict u) r n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start, hu.2, DirectArrow.root, stage, resultType]
    exact congrArg (fun t => M.arrow _ _ t _) (ih (Nat.le_of_lt h))

theorem extend_restrict {u : ι ⊕ Fin k → M.Ty} (hu : Expanded p M e R r u) :
    extend p M e (restrict u) r = u := by
  funext i
  cases i with
  | inl => rfl
  | inr j => exact (start_eq p M e R r hu (j.val + 1) j.isLt).symm

theorem project_iff :
    (∃ u, restrict u = v ∧ Expanded p M e R r u) ↔ R v r := by
  constructor
  · rintro ⟨u, rfl, h⟩
    exact h.1
  · exact fun h => ⟨extend p M e v r, rfl, (extend_iff p M e R v r).mpr h⟩

end Projection

section Applications
open SignedStructural

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "F" => Directed.Row d K

/-- Each application names its own checked argument and enclosing computation.
The output of a private stage is precisely the next callee or the live result.
Any additional constraints on arguments and effects stay in R. -/
theorem emit_iff (e : Fin k → F) (R : (ι → T) → (κ → F) → Prop)
    (v : ι → T) (r : κ → F) (checked : Fin k → ι) (now : Fin k → κ) :
    (∃ u, restrict u = v ∧ Expanded p M e R r u ∧
      ∀ j, Subtype (u (.inr j))
        (.arrow (u (.inl (checked j))) [] (u (stage p j).output) (r (now j)))) ↔
    R v r ∧ ∀ j, Subtype (v (checked j)) (v (p.input j)) ∧ RowLe (r (p.latent j)) (r (now j)) := by
  constructor
  · rintro ⟨u, rfl, h, calls⟩
    refine ⟨h.1, fun j => ?_⟩
    have call := calls j
    rw [h.2 j] at call
    obtain ⟨domain, result⟩ := (DirectArrow.demand_iff (stage p j) (e j) u r
      (u (.inl (checked j)), []) (u (stage p j).output, r (now j))).mp call
    exact ⟨domain.1, result.2⟩
  · rintro ⟨h, edges⟩
    obtain ⟨u, rfl, hu⟩ := (project_iff p M e R v r).mpr h
    refine ⟨u, rfl, hu, fun j => ?_⟩
    rw [hu.2 j]
    exact (DirectArrow.demand_iff (stage p j) (e j) u r
      (u (.inl (checked j)), []) (u (stage p j).output, r (now j))).mpr
        ⟨⟨(edges j).1, row_bottom _⟩, .refl _, (edges j).2⟩

end Applications

/-- Read a bounded sequence of arrow triples, following outputs only. -/
def walk {α : Type w} (lookup : α → Option (Ports α κ)) : Nat → α → List (Ports α κ)
  | 0, _ => []
  | fuel+1, i =>
    match lookup i with
    | none => []
    | some a => a :: walk lookup fuel a.output

def lift (a : Ports ι κ) : Ports (ι ⊕ Fin k) κ :=
  ⟨.inl a.input, .inl a.output, a.latent⟩

variable (live : ι → Option (Ports ι κ))

/-- Old port table. The retained subgraph cannot point to a private name. -/
def table : ι ⊕ Fin k → Option (Ports (ι ⊕ Fin k) κ)
  | .inl i => (live i).map lift
  | .inr j => some (stage p j)

theorem walk_live (fuel : Nat) (i : ι) :
    walk (table p live) fuel (.inl i) = (walk live fuel i).map lift := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    cases h : live i with
    | none => simp [walk, table, h]
    | some a =>
      rw [walk, table, h, walk.eq_2 live, h]
      exact congrArg (List.cons (lift a)) (ih a.output)

/-- The first n physical declarations in reverse order recover the suffix
starting n applications from the retained result. The rest of the trace
continues on that result, even if the retained table has cycles. -/
theorem recover (n : Nat) (h : n ≤ k) (fuel : Nat) :
    walk (table p live) (n + fuel) (start p n h) =
      (List.ofFn fun j : Fin n => stage p (j.castLE h)).reverse ++
        (walk live fuel p.result).map lift := by
  induction n with
  | zero => simpa [start] using walk_live p live fuel p.result
  | succ n ih =>
    rw [Nat.succ_add, start, walk, table, List.ofFn_succ_last, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.cons_append]
    exact congrArg (List.cons (stage p ⟨n,h⟩)) (ih (Nat.le_of_lt h))

theorem walk_take {α : Type w} (lookup : α → Option (Ports α κ))
    (m n : Nat) (h : m ≤ n) (i : α) :
    (walk lookup n i).take m = walk lookup m i := by
  induction m generalizing n i with
  | zero => simp [walk]
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero m h)
    | succ n =>
      cases get : lookup i with
      | none => simp [walk, get]
      | some a => simp [walk, get, ih n (Nat.le_of_succ_le_succ h) a.output]

/-- Stopping early, including inside the private prefix, preserves every
observed triple in order. -/
theorem observe (n : Nat) (h : n ≤ k) (fuel : Nat) :
    walk (table p live) fuel (start p n h) =
      ((List.ofFn fun j : Fin n => stage p (j.castLE h)).reverse ++
        (walk live fuel p.result).map lift).take fuel := by
  rw [← recover p live n h fuel, walk_take _ _ _ (Nat.le_add_left fuel n)]

end Yulang.SpineProjection
