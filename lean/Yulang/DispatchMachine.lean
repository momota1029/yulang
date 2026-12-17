import Yulang.DispatchProgram

/-!
# Work and results of the loop on an entire call path

Use `Execution` to read this proof. Calls use no fuel and reuse an already
compiled static graph. `sound` quantifies over every completed execution.
`total` produces one and bounds the number of pops. In contrast, the
right side of `exact_iff` mentions no trace of the algorithm. The bounds
count work in this dispatch pass, not graph construction or general
inference.
-/
namespace Yulang.UnifiedInference.DispatchChain.Machine

open Fresh (Base)
open SccProjection (Graph Bounded)
open SccProjection.Components (transpose)
open SccProjection.Packed (Word State initial solve Finishes)
open PackedDispatch (decode lookup aggregate)
open PackedDispatch.Rust (Run finishes_iff)

variable {ι : Type} {cap : ι → Base} {cs : Trace ι} {sites : List Nat}

theorem unique {g : Graph} {s a b : State} {m n : Nat}
    (h : Run g s m a) (other : Run g s n b) : n = m ∧ b = a := by
  induction h generalizing n b with
  | empty => cases other; exact ⟨rfl, rfl⟩
  | next _ ih =>
    cases other with
    | next h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem repack : ∀ w : Word, PackedDispatch.pack (decode w .float) (decode w .rat) = w :=
  by decide +kernel

def seed (cap : ι → Base) (c : Call ι) (caller : Words) :=
  let cache := prepare cap c.callee
  let args := receive cache.after.size (direct c.args) (transmit c.links caller)
  fun i => SccProjection.Packed.read args i

def combine (cap : ι → Base) (c : Call ι) (st : State) : Words :=
  let cache := prepare cap c.callee
  fun i => SccProjection.Packed.read cache.static i ||| SccProjection.Packed.read st.table i

def cost (d : Definition ι) :=
  d.graph.size + 4 * SccProjection.Local.arcCount d.graph

def pops : Trace ι → Nat
  | [] => 0
  | c::cs => pops cs + cost c.callee

theorem launch (cap : ι → Base) (c : Call ι) (caller : Words) (h : Bounded c.callee.graph) :
    ∃ k st, k ≤ cost c.callee ∧
      Run (transpose c.callee.graph) (initial (transpose c.callee.graph) (seed cap c caller)) k st ∧
      combine cap c st = enter (prepare cap c.callee) c.args c.links caller := by
  let D := fun i => decode (seed cap c caller i)
  obtain ⟨k,le,exec⟩ := PackedDispatch.work h D
  have id : PackedDispatch.encode D = seed cap c caller := by
    funext i
    exact repack _
  refine ⟨k,_,le,?_,rfl⟩
  rw [←id]
  exact finishes_iff.mpr exec

inductive Execution (cap : ι → Base) : Trace ι → Nat → Words → Prop where
  | empty : Execution cap [] 0 (fun _ => 0)
  | more {c : Call ι} {cs : Trace ι} {k steps caller st} :
      Execution cap cs k caller →
      Run (transpose c.callee.graph) (initial (transpose c.callee.graph) (seed cap c caller)) steps st →
      Execution cap (c::cs) (k + steps) (combine cap c st)

theorem total (cap : ι → Base) (ok : ValidTrace cs) :
    ∃ steps, steps ≤ pops cs ∧ Execution cap cs steps (run cap cs) := by
  induction cs with
  | nil => exact ⟨_,Nat.le_refl _,.empty⟩
  | cons c cs ih =>
    obtain ⟨steps,lim,h⟩ := ih ok.1
    obtain ⟨k,st,le,exec,eq⟩ := launch cap c (run cap cs) ok.2.1
    rw [run,←eq]
    exact ⟨_,Nat.add_le_add lim le,.more h exec⟩

theorem sound {k : Nat} {words : Words} (ok : ValidTrace cs) (h : Execution cap cs k words) :
    k ≤ pops cs ∧ words = run cap cs := by
  induction h with
  | empty => exact ⟨Nat.le_refl _,rfl⟩
  | @more c cs k steps caller st _ exec ih =>
    obtain ⟨lim,rfl⟩ := ih ok.1
    obtain ⟨m,res,le,loop,eq⟩ := launch cap c (run cap cs) ok.2.1
    obtain ⟨rfl,rfl⟩ := unique loop exec
    exact ⟨Nat.add_le_add lim le,eq⟩

theorem exact_iff {k : Nat} {words : Words} (ok : ValidTrace cs)
    (h : Execution cap cs k words) (inside : ∀ j ∈ sites, j < arity cs) (b : Base) :
    PackedDispatch.Rust.decideKey (aggregate words sites) = some b ↔ Required cap cs sites b := by
  rw [PackedDispatch.Rust.key_eq,(sound ok h).2]
  exact DispatchChain.exact_iff cap ok inside b

end Yulang.UnifiedInference.DispatchChain.Machine
