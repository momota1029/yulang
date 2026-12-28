import Yulang.DispatchMachine

/-!
# Evidence at the scalar register boundary

`recover` reads the solved key even if arithmetic or a reference read
left no tag on the copied scalar. The value itself stays untouched. The
declarative condition for supplying a missing tag is exactly `Required`,
quantified over every admissible assignment. Selection by an upper
bound alone cannot discharge this condition.

The second boundary is a dictionary body's register frame. Its fixed
product layout keeps the selected keys, including lazy conversions.
A recursive jump must preserve every such choice. Theorems here concern
the scalar leaves after matching the shapes, given a bounded dispatch
trace and payload membership in its source. They do not infer this
membership from Rust's syntax or prove the compiler's shape matching.
-/
namespace Yulang.UnifiedInference.DispatchRegisters

open Fresh (Base)
open AssociatedBounds (Admissible)
open DispatchRepresentation (Item Safe attach use bit atom_contains)
open DispatchChain (Trace Words ValidTrace arity Required denote)
open DispatchChain.Machine (Execution)
open PackedDispatch (aggregate)

inductive Tag where
  | exact (kind : Base)
  | upper (bound : Option Base)
  deriving DecidableEq

namespace Tag

def key : Tag → Option Base
  | .exact b => some b
  | .upper b => b

/-- A lazy tag can have a payload narrower than the dictionary's key. -/
def Holds {α} (v : Item α) : Tag → Prop
  | .exact t => v.kind = t
  | .upper none => True
  | .upper (some t) => v.kind.below t

def recover (t : Tag) (selected : Option Base) : Tag :=
  match selected with
  | none => t
  | some target =>
    match t.key with
    | none => .upper (some target)
    | some old =>
      if old ≠ target ∧ old.below target then .upper (some target) else t

theorem unchanged (t : Tag) : t.recover none = t := rfl

/-- A known maximal bound cannot change, even when the selected key came
from a more local specialization. An untagged value still needs lookup. -/
theorem recover_maximal (t : Tag) (selected : Option Base)
    (closed : t.key = some .bool ∨ t.key = some .str ∨ t.key = some .float) :
    t.recover selected = t := by
  cases selected with
  | none => rfl
  | some target =>
    unfold recover
    rcases closed with h | h | h <;> rw [h] <;> cases target <;> rfl

theorem selected {t : Tag} {b : Base} (le : ∀ a, t.key = some a → a.below b) :
    (t.recover (some b)).key = some b := by
  simp only [recover]
  cases h : t.key with
  | none => rfl
  | some a =>
    have ok := le a h
    by_cases eq : a = b
    · simp [eq, h]
    · simp [eq, ok, key]

theorem preserved {α} {v : Item α} {t : Tag} {b : Base}
    (init : t.Holds v) (ok : v.kind.below b) : (t.recover (some b)).Holds v := by
  simp only [recover]
  split
  · exact ok
  · split
    · exact ok
    · exact init

/-- Indexing a homogeneous pack keeps its common key. The tags need
not agree on eager vs lazy conversion. A single candidate key without
evidence for every member is insufficient. -/
theorem read_pack {α} {xs : List (Item α × Tag)} {b : Base}
    (all : ∀ p ∈ xs, p.2.Holds p.1 ∧ p.2.key = some b)
    (i : Nat) (ok : i < xs.length) :
    (upper (some b)).Holds (xs[i].1) := by
  obtain ⟨holds, equal⟩ := all xs[i] (List.getElem_mem ok)
  generalize xs[i] = p at *
  rcases p with ⟨v, t⟩
  cases t with
  | exact k =>
    have h : v.kind = k := holds
    have eq : k = b := Option.some.inj equal
    change v.kind.below b
    rw [h, eq]
    exact Base.refl _
  | upper key =>
    have eq : key = some b := equal
    subst key
    exact holds

def prepare (fixed : Bool) (t : Tag) := if fixed then t else upper none

/-- Exact registers require the same physical layout. Lazy ones use the
same dictionary, so either an exact or a lazy payload of that key works. -/
def accepts (dst src : Tag) : Bool :=
  match dst with
  | .exact a => decide (src = .exact a)
  | .upper (some a) => decide (src.key = some a)
  | .upper none => true

/-- The first payload of a recursive frame can already be converted while
a later one is not. Keep its key, but do not promise that layout. The
kinds with nothing below them have one layout, so they stay exact. -/
def reentrant : Tag → Tag
  | .exact .rat => .upper (some .rat)
  | .exact .float => .upper (some .float)
  | t => t

theorem reentrant_key (t : Tag) : t.reentrant.key = t.key := by
  cases t with
  | exact b => cases b <;> rfl
  | upper _ => rfl

theorem reentrant_holds {α} {v : Item α} {t : Tag} (h : t.Holds v) :
    t.reentrant.Holds v := by
  cases t with
  | exact b =>
    have kind : v.kind = b := h
    cases b <;> first | exact h | (change v.kind.below _; rw [kind]; exact Base.refl _)
  | upper _ => exact h

/-- The key which an entry supplies to an untagged payload. -/
def completes (dst src : Tag) : Option Base :=
  match src with
  | .upper none =>
    match dst.key with
    | some .int => some .int
    | some .str => some .str
    | some .bool => some .bool
    | _ => none
  | _ => none

/-- Once the ascription has bounded the payload by the supplied key, the
stored value is exact and needs no conversion. That bound is a premise
here. The checked image, not this table, establishes it. -/
theorem completed {α} {dst src : Tag} {v : Item α} {b : Base}
    (chosen : dst.completes src = some b) (bounded : v.kind.below b) :
    dst.key = some b ∧ (Tag.exact b).Holds v := by
  unfold completes at chosen
  split at chosen
  · split at chosen <;> cases chosen <;> rename_i key <;>
      refine ⟨key, ?_⟩ <;> revert bounded <;>
      cases h : v.kind <;> simp_all [Holds, Base.below]
  · cases chosen

def Preserves (dst src : Tag) :=
  (∀ b, dst = exact b → src = exact b) ∧
  (∀ b, dst.key = some b → src.key = some b)

theorem accepts_iff (dst src : Tag) : dst.accepts src ↔ dst.Preserves src := by
  cases dst with
  | exact a => simp [Preserves,accepts,key]; rintro rfl; rfl
  | upper b =>
    cases b <;> simp [Preserves,accepts,key]
    exact decide_eq_true_iff

theorem move {α} {dst src : Tag} {v : Item α}
    (compatible : dst.accepts src) (h : src.Holds v) : dst.Holds v := by
  cases dst with
  | exact a =>
    rw [((accepts_iff ..).mp compatible).1 a rfl] at h
    exact h
  | upper b =>
    cases b with
    | none => trivial
    | some a =>
      have eq := ((accepts_iff ..).mp compatible).2 a rfl
      cases src with
      | exact b =>
        cases Option.some.inj eq
        exact h.symm ▸ Base.refl v.kind
      | upper o =>
        cases (show o = some a from eq)
        exact h

end Tag

variable {ι : Type} {cap : ι → Base} {cs : Trace ι} {steps : Nat} {ws : Words}
  {sites : List Nat}

def decision (ws : Words) (sites : List Nat) :=
  PackedDispatch.Rust.decideKey (aggregate ws sites)

/-- No register type is assumed at an untagged read. -/
theorem missing_iff (valid : ValidTrace cs) (run : Execution cap cs steps ws)
    (inside : ∀ i ∈ sites, i < arity cs) (b : Base) :
    ((Tag.upper none).recover (decision ws sites)).key = some b ↔
    Required cap cs sites b := by
  rw [← DispatchChain.Machine.exact_iff valid run inside]
  unfold decision
  cases PackedDispatch.Rust.decideKey (aggregate ws sites) <;> rfl

/-- The VM can omit a conversion on exact registers only. -/
def demand {α γ} (convert : Base → Item α → Item α) (dispatch : Base → Item α → γ)
    (v : Item α) : Tag → Option γ
  | .exact a => some (dispatch a v)
  | .upper b => b.map fun a => use convert dispatch (attach a v)

theorem demanded {α γ} {v : Item α} {t : Tag} {b : Base}
    (convert : Base → Item α → Item α) (identity : convert v.kind v = v)
    (dispatch : Base → Item α → γ) (init : t.Holds v) (key : t.key = some b) :
    demand convert dispatch v t = some (dispatch b (convert b v)) := by
  cases t with
  | exact a =>
    cases Option.some.inj key
    rw [show b = v.kind from init.symm, identity]
    rfl
  | upper o =>
    cases (show o = some b from key)
    rfl

/-- A bare scalar may lose its old tag. Once a required key is found,
the same register can be copied into any number of fixed frames. -/
theorem faithful {α γ} {v : Item α} {ξ : ι → Base} {b : Base}
    (valid : ValidTrace cs) (run : Execution cap cs steps ws)
    (inside : ∀ i ∈ sites, i < arity cs) (needed : Required cap cs sites b)
    (ok : Admissible cap ξ)
    (actual : ∃ i ∈ sites, denote cap cs i ξ (.scalar (bit v.kind)))
    (prior : Tag) (init : prior.Holds v) (le : ∀ a, prior.key = some a → a.below b)
    (convert : Base → Item α → Item α) (identity : convert v.kind v = v)
    (dispatch : Base → Item α → γ) :
    let out := Tag.prepare true (prior.recover (decision ws sites))
    out.Holds v ∧ out.key = some b ∧ Safe (attach b v) ∧
    demand convert dispatch v out = some (dispatch b (convert b v)) := by
  have hit : decision ws sites = some b :=
    (DispatchChain.Machine.exact_iff valid run inside b).mpr needed
  have safe := (atom_contains ..).mp ((needed.2 ξ ok _).mp actual)
  have holds := Tag.preserved init safe
  have chosen := Tag.selected le
  rw [hit]
  exact ⟨holds, chosen, safe, demanded convert identity dispatch holds chosen⟩

/-- A recursive jump uses exactly the same keys on every fixed leaf.
Layout and source membership are explicit premises. -/
theorem transfer {α} {frame src : Tag} {v : Item α} {b : Base}
    (matchKey : frame.key = some b) (ok : (Tag.prepare true frame).accepts src)
    (source : src.Holds v) :
    src.key = some b ∧ frame.Holds v ∧ Safe (attach b v) := by
  have accepted : frame.accepts src := ok
  have holds := Tag.move accepted source
  refine ⟨((Tag.accepts_iff ..).mp accepted).2 _ matchKey, holds, ?_⟩
  cases frame with
  | exact t =>
    cases Option.some.inj matchKey
    exact holds.symm ▸ Base.refl v.kind
  | upper t =>
    cases (show t = some b from matchKey)
    exact holds

/-! Compare all scalar tags, including the missing one, with the Rust
implementation. The input order is generated again inside Lean. -/
namespace Audit

def keys : List (Option Base) := none :: Base.names.map some

def tags : List Tag := Base.names.map .exact ++ keys.map .upper

theorem complete (t : Tag) : t ∈ tags := by
  cases t with
  | exact b => simp [tags, Base.complete]
  | upper b => cases b <;> simp [tags, keys, Base.complete]

abbrev Row := Tag × List Tag × List Tag × List Bool

def entry (t : Tag) : Row :=
  (t, keys.map t.recover, [t.prepare false,t.prepare true,t.reentrant], tags.map t.accepts)

def check (observed : List Row) := decide (observed = tags.map entry)

theorem entry_iff {observed : List Row} (h : check observed) {t : Tag}
    {chosen prepared : List Tag} {moves : List Bool} :
    (t,chosen,prepared,moves) ∈ observed ↔
      chosen = keys.map t.recover ∧ prepared = [t.prepare false,t.prepare true,t.reentrant] ∧
      moves = tags.map t.accepts := by
  have eq : observed = tags.map entry := of_decide_eq_true h
  rw [eq,List.mem_map]
  constructor
  · rintro ⟨a,_,h⟩
    cases h
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨t,complete t,rfl⟩

end Audit

end Yulang.UnifiedInference.DispatchRegisters
