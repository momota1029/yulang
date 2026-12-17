import Yulang.DispatchChain

/-!
# Per-call numeric dispatch from unbounded chains of shared bodies

The declarative semantics below talks only about paths and sets of tags.
There is no intermediate representation invariant in the hypotheses of
`exact_iff` or `faithful`. A single assignment is used throughout the
chain, including when the same variable occurs in several bodies.

The newest call is at the head. A wire gives arbitrary pairs of port
numbers, already resolved by instantiation or field projection. A
destination can be repeated and a body can be reused. The static cache
depends on the definition and caps only. The dynamic table depends on
the call. Within a body SCCs may be arbitrary.
-/
namespace Yulang.UnifiedInference.DispatchChain

open Fresh (Base)
open AssociatedBounds (Query Source Admissible atom)
open SccProjection (Graph Bounded)
open SccProjection.Packed (Word read)
open DispatchRepresentation (Wider Item Safe attach use bit)
open DispatchTransport (Meaning Info Data Models Links transport Valid Exact
    body EmptyInfo)
open PackedDispatch (decode lookup aggregate grouped)

variable {ι : Type} {cap : ι → Base}

structure Definition (ι : Type) where
  graph : Graph
  terms : Nat → Source ι

def query (cap : ι → Base) (d : Definition ι) : Query ι :=
  ⟨d.graph, 0, d.terms, cap⟩

structure Call (ι : Type) where
  callee : Definition ι
  args : Inputs
  links : Links

abbrev Trace (ι : Type) := List (Call ι)

def arity : Trace ι → Nat
  | [] => 0
  | c::_ => c.callee.graph.size

def ValidTrace : Trace ι → Prop
  | [] => True
  | c::cs =>
      ValidTrace cs ∧ Bounded c.callee.graph ∧
      (∀ a ∈ c.args, a.1 < c.callee.graph.size) ∧
      Valid (arity cs) c.callee.graph.size c.links

def denote (cap : ι → Base) : Trace ι → Meaning ι
  | [] => fun _ => EmptyInfo
  | c::cs =>
      body (query cap c.callee)
        (DispatchTransport.union (tags c.args) (transport c.links (denote cap cs)))

def Required (cap : ι → Base) (cs : Trace ι) (sites : List Nat) (b : Base) :=
  Wider b ∧ ∀ ξ, Admissible cap ξ → ∀ t,
    (∃ i ∈ sites, denote cap cs i ξ t) ↔ (atom b).Has t

/-- A compiler may share the same cache across several calls of d. -/
def prepare (cap : ι → Base) (d : Definition ι) := PackedDispatch.build (query cap d)

abbrev Words := Nat → Word

def enter (cache : PackedDispatch.Cache) (args : Inputs) (links : Links) (caller : Words) :
    Words :=
  let fromCaller := transmit links caller
  let table := receive cache.after.size (direct args) fromCaller
  PackedDispatch.apply cache (fun i => decode (read table i))

def run (cap : ι → Base) : Trace ι → Words
  | [] => fun _ => 0
  | c::cs => enter (prepare cap c.callee) c.args c.links (run cap cs)

def choose (cap : ι → Base) (cs : Trace ι) (sites : List Nat) :=
  lookup (aggregate (run cap cs) sites)

variable {cs : Trace ι} {sites : List Nat}

private theorem received {c : Call ι} (H : ValidTrace (c::cs))
    (ih : Models cap (arity cs) (denote cap cs) fun i => decode (run cap cs i)) :
    Models cap c.callee.graph.size
      (DispatchTransport.union (tags c.args) (transport c.links (denote cap cs)))
      fun i => decode (read (receive (prepare cap c.callee).after.size
        (direct c.args) (transmit c.links (run cap cs))) i) := by
  have size : (prepare cap c.callee).after.size = c.callee.graph.size := by
    simp [prepare,query,PackedDispatch.build,SccProjection.Components.transpose]
  rw [size]
  exact receive_correct (direct_correct c.args) (transmit_correct H.2.2.2 ih)

theorem run_correct (cap : ι → Base) (h : ValidTrace cs) :
    Models cap (arity cs) (denote cap cs) fun i => decode (run cap cs i) := by
  induction cs with
  | nil => intro i hi; exact False.elim ((Nat.not_lt_zero i) hi)
  | cons c cs ih =>
    have model := received h (ih h.1)
    intro i lt b wide
    dsimp only [run,enter,prepare,denote]
    rw [PackedDispatch.apply_eq (q := query cap c.callee) h.2.1 lt _ b wide]
    exact (model.run (q := query cap c.callee) h.2.1) i lt b wide

theorem at_group (cap : ι → Base) (h : ValidTrace cs)
    (inside : ∀ j ∈ sites, j < arity cs) :
    Models cap 1 (fun _ => grouped (denote cap cs) sites)
      fun _ => decode (aggregate (run cap cs) sites) := by
  cases cs with
  | nil =>
    have nil : sites = [] := by
      cases sites with
      | nil => rfl
      | cons i _ => exact False.elim (Nat.not_lt_zero i (inside i List.mem_cons_self))
    subst sites
    intro _ _ b _
    have none : grouped (denote cap []) [] = EmptyInfo := by
      funext ξ t
      simp [grouped,EmptyInfo]
    dsimp only
    rw [none]
    simpa [aggregate,decode,DispatchTransport.zero] using
      (DispatchTransport.empty (cap := cap) (b := b))
  | cons c rest =>
    have model := received h (run_correct cap h.1)
    exact PackedDispatch.group_model (q := query cap c.callee) h.2.1 model _ inside

theorem exact_iff (cap : ι → Base) (h : ValidTrace cs) (inside : ∀ j ∈ sites, j < arity cs)
    (b : Base) : choose cap cs sites = some b ↔ Required cap cs sites b := by
  rw [choose,PackedDispatch.lookup_eq]
  exact (at_group cap h inside).key_iff (i := 0) (by decide) b

/-- Equality holds before consuming the result. The comparison may
therefore observe the selected role's result type and its effects. -/
theorem faithful {b result : Base} (h : ValidTrace cs)
    (inside : ∀ j ∈ sites, j < arity cs) (chosen : choose cap cs sites = some b)
    {ξ : ι → Base} (ok : Admissible cap ξ)
    (ty : ∀ t, (∃ i ∈ sites, denote cap cs i ξ t) ↔ (atom result).Has t)
    {α β γ} {v : Item α}
    (actual : ∃ i ∈ sites, denote cap cs i ξ (.scalar (bit v.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b v) ∧ use convert dispatch (attach b v) = dispatch result (convert result v) := by
  rw [choose,PackedDispatch.lookup_eq] at chosen
  exact (at_group cap h inside).faithful (i := 0) (by decide)
    chosen ok (result := result) ty actual convert dispatch

end Yulang.UnifiedInference.DispatchChain
