import Yulang.PendingTuple
import Yulang.WeakKeys
import Yulang.RustPacked

/-!
# A positional demand through an optional default (§3b.3, §6.4)

An unconstrained result can retain a structured lower bound outside
the shape equations. A projection of that result needs its shape.
Route the demand over the value predecessor graph of the open solve,
before adding the fallback flows. The fallback and the supplied value
must support the same positional layout as a branch join. No term
or effectful expression is evaluated in this pass.

The solver for the surrounding product is separate. We parameterize
over the preorder of component types (in particular the constraints
on callbacks), and preserve the requirement that other components
admit a common upper bound. Source elaboration, graph construction,
and the correspondence between a Rust port and a component are not
assumed to follow from a successful replay.
-/
namespace Yulang.UnifiedInference.SccProjection.DefaultTuple

open PendingTuple (Holds Product)

variable {α : Type}

/-- The ordinary structural join, including its arity constraint. -/
def Compatible (le : α → α → Prop) (x y : List α) :=
  ∃ h : x.length = y.length, ∃ u : Fin x.length → α,
    ∀ i, le x[i] (u i) ∧ le y[Fin.cast h i] (u i)

/-- The same join after a consumer has linked field j. -/
def Project (le : α → α → Prop) (x y : List α) (j : Nat) (out : α) :=
  ∃ h : x.length = y.length, ∃ u : Fin x.length → α,
    (∀ i, le x[i] (u i) ∧ le y[Fin.cast h i] (u i)) ∧
      ∃ hj : j < x.length, u ⟨j,hj⟩ = out

/-- In particular the fallback contributes even when the input is
known present in this particular invocation. -/
theorem both (le : α → α → Prop) (x y : List α) (j : Nat) (out : α) :
    Project le x y j out ↔ Compatible le x y ∧ Holds le x j out ∧ Holds le y j out := by
  constructor
  · rintro ⟨width,upper,ok,h,rfl⟩
    have v := ok ⟨j,h⟩
    exact ⟨⟨width,upper,ok⟩, ⟨h,v.1⟩, ⟨width ▸ h,v.2⟩⟩
  · rintro ⟨⟨width,upper,ok⟩,⟨h,xj⟩,⟨_,yj⟩⟩
    let key : Fin x.length := ⟨j,h⟩
    refine ⟨width,fun i => if i = key then out else upper i,?_,h,ite_eq_left rfl⟩
    intro i
    dsimp only
    split
    · next eq => subst i; exact ⟨xj,yj⟩
    · exact ok i

/-- §4.7b. Even a position present in both alternatives requires
one common tuple arity. This constrains projection, not formation
of the union or passing its value unchanged. -/
theorem no_project_of_length_ne (le : α → α → Prop) (x y : List α)
    (h : x.length ≠ y.length) (j : Nat) (out : α) : ¬ Project le x y j out := by
  rintro ⟨width, _⟩
  exact h width

theorem solutions (le : α → α → Prop) (refl : ∀ a, le a a)
    (x y : List α) (j : Nat) (out : α) (rest : Prop) :
    (rest ∧ Project le x y j out) ↔
      (rest ∧ Compatible le x y ∧ Product le x j out ∧ Product le y j out) := by
  simp only [both,PendingTuple.product_iff le refl]

/-- Apply also to the latent operations of a pair of callbacks at
the projected field. A sibling has no inclusion edge into this row. -/
theorem rows (supplied fallback allowed : α → Prop) :
    (∀ key, supplied key ∨ fallback key → allowed key) ↔
      (∀ key, supplied key → allowed key) ∧ (∀ key, fallback key → allowed key) :=
  ⟨fun h => ⟨fun k x => h k (.inl x),fun k y => h k (.inr y)⟩,
    fun h k => Or.rec (h.1 k) (h.2 k)⟩


/-- An optional field introduces a directed child edge only when its
producer actually has that field. Duplicated edges impose the same
constraint and can be dropped by the graph worklist. -/
def edges {κ : Type} (src dst : κ → Option α) (required optional : List κ) :=
  (required ++ optional).filterMap fun k => do
    let x ← src k
    let y ← dst k
    some (x,y)

theorem linked {κ : Type} (src dst : κ → Option α) (required optional : List κ) (x y : α) :
    (x,y) ∈ edges src dst required optional ↔
      ∃ k, (k ∈ required ∨ k ∈ optional) ∧ src k = some x ∧ dst k = some y := by
  simp only [edges,List.mem_filterMap,List.mem_append]
  apply exists_congr
  intro k
  cases src k <;> cases dst k <;> simp

theorem optional {κ : Type} (le : α → α → Prop) (src dst : κ → Option α)
    (required optional : List κ) :
    (∀ e ∈ edges src dst required optional, le e.1 e.2) ↔
      (∀ k ∈ required, ∀ x y, src k = some x → dst k = some y → le x y) ∧
      (∀ k ∈ optional, ∀ x y, src k = some x → dst k = some y → le x y) := by
  constructor
  · intro h
    exact ⟨fun k r x y a b => h (x,y) ((linked _ _ _ _ _ _).mpr ⟨k,.inl r,a,b⟩),
      fun k r x y a b => h (x,y) ((linked _ _ _ _ _ _).mpr ⟨k,.inr r,a,b⟩)⟩
  · rintro ⟨r,o⟩ ⟨x,y⟩ e
    obtain ⟨k,req | opt,a,b⟩ := (linked _ _ _ _ _ _).mp e
    · exact r k req x y a b
    · exact o k opt x y a b


abbrev Layout := List (Nat × Nat)
def links (src dst : Layout) (required optional : List Nat) (sent : Layout) :=
  decide (edges (fun i => src.lookup i) (fun i => dst.lookup i) required optional = sent)

theorem verified {src dst sent : Layout} {required optional : List Nat}
    (ok : links src dst required optional sent) (x y : Nat) :
    (x,y) ∈ sent ↔
      ∃ k, (k ∈ required ∨ k ∈ optional) ∧ src.lookup k = some x ∧ dst.lookup k = some y := by
  unfold links at ok
  rw [← of_decide_eq_true ok]
  exact linked _ _ _ _ _ _

abbrev Needed (g : Graph) (reads : List Nat) (i : Nat) :=
  ∃ j, j < g.size ∧ j ∈ reads ∧ Path g j i

abbrev Run (g : Graph) (reads : List Nat) :=
  PackedDispatch.Rust.Run g (Packed.initial g (WeakKeys.seed reads))

variable {g : Graph} {reads : List Nat} {pops : Nat} {endState : Packed.Buffer 1}

theorem execution (ok : Bounded g) (run : Run g reads pops endState) (i : Nat) :
    (Packed.read endState.table i).getLsbD 0 ↔ Needed g reads i := by
  obtain ⟨_,_,done⟩ := WeakKeys.cost ok reads
  obtain ⟨_,rfl⟩ := run.unique (PackedDispatch.Rust.finishes_iff.mpr done)
  exact WeakKeys.visited ok reads i

/-- Apart from initializing the bitmap, at most one pop per port
and one per arc. Multiplicity of initial reads does not change this. -/
theorem bounded (ok : Bounded g) (roots : List Nat) :
    ∃ n s, n ≤ g.size + Local.arcCount g ∧ Run g roots n s := by
  obtain ⟨n,cost,done⟩ := WeakKeys.cost ok roots
  exact ⟨n,_,cost,PackedDispatch.Rust.finishes_iff.mpr done⟩

def check (before : Graph) (roots : List Nat) (port : Nat) (included : Bool) :=
  decide (port < before.size) && roots.all (fun i => decide (i < before.size)) &&
    before.toList.all (fun row => row.all fun j => decide (j < before.size)) &&
    decide (WeakKeys.reach before roots port = included)

theorem checked {i : Nat} {included : Bool} (ok : check g reads i included) :
    included ↔ Needed g reads i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Array.all_toList,
    Array.all_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨_,edges⟩,eq⟩ := ok
  have valid : Bounded g := by
    intro a b h
    have inside := source_lt h
    apply edges a inside b
    simpa [next,inside] using h
  rw [← eq]
  exact WeakKeys.visited valid reads i


/-- Reopening a union after the default was generalized retains the
same unconditional branch. A still-conditional spread is kept apart. -/
theorem forced {i : Nat} {hit : Bool} (unconditional : Bool)
    (ok : check g reads i hit) :
    (unconditional && hit) ↔ unconditional ∧ Needed g reads i := by
  rw [Bool.and_eq_true,checked ok]

/-- Same one-bit program as execution. The graph here is already
oriented from a consumer to its producers. -/
def source :=
  r#"// Generated by lean/RunRustDefaultTuple.lean. See DefaultTuple.execution.
use super::*;

impl Graph {
    pub(in super::super) fn default_reads(&self, reads: &[Id]) -> Vec<bool> {
        if reads.is_empty() {
            return Vec::new();
        }
        let mut table = vec![false; self.ports.len()];
        let mut stack = Vec::new();
        for &i in reads {
            table[i] = true;
        }
        for (i, seed) in table.iter_mut().enumerate() {
            if *seed {
                stack.push((i, true));
                *seed = false;
            }
        }
        while let Some((i, sent)) = stack.pop() {
            let old = table[i];
            let joined = old | sent;
"# ++ (PackedDispatch.Rust.program.rust "            ").replace "&after[i]" "&self.ports[i].before" ++
  r#"        }
        table
    }
}
"#

end Yulang.UnifiedInference.SccProjection.DefaultTuple
