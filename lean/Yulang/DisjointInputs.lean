import Yulang.CaseValues
import Yulang.SequenceSources

/-!
# Disjoint demands on the remaining argument (§4.1, §6.3, §6.5)

A fixed sequence may demand a structured value from one occurrence of a parameter
and a scalar from another. A partial call still has a type in this case.
In the first-order value interpretation its remaining parameter is empty.

Work on the directed constraints after resolving the operations and the
field paths. Edges point from a requirement back to its suppliers. Concrete
payload checks, previously supplied values and later applications can impose
arbitrary further restrictions on the same assignment. The classification
of the Rust ports and decomposition of structured constraints are inputs.
-/
namespace Yulang.DisjointInputs

open CaseValues
open SequenceSources (Edge Reached)

variable {F : Type}

def scalar : Ty F
  | .literal _ => True
  | _ => False

def structured : Ty F := fun v => ¬ scalar v

theorem incompatible (v : Value F) : scalar v → structured v → False :=
  fun h k => k h

theorem pair (a b : Ty F) : Ty.Le (Ty.pair a b) structured := by
  intro v h
  cases v <;> simp [Ty.pair, structured, scalar] at *

theorem record : Ty.Le (Ty.records (F := F)) structured := by
  intro v h
  cases v <;> simp [Ty.records, structured, scalar] at *

theorem list (a : Ty F) : Ty.Le (Ty.list a) structured := by
  intro v h
  cases v <;> simp [Ty.list, structured, scalar] at *

theorem variant (k : Nat) (a : Ty F) : Ty.Le (Ty.variant k a) structured := by
  intro v h
  cases v <;> simp [Ty.variant, structured, scalar] at *

theorem nominal (id k : Nat) (a : Ty F) : Ty.Le (Ty.nominal id k a) structured := by
  intro v h
  cases v <;> simp [Ty.nominal, structured, scalar] at *

structure Bounds (a b : List Nat) (t : Nat → Ty F) : Prop where
  literals : ∀ i ∈ a, Ty.Le (t i) scalar
  structures : ∀ i ∈ b, Ty.Le (t i) structured

def Flow (edges : List Edge) (t : Nat → Ty F) : Prop :=
  ∀ i j, (i,j) ∈ edges → Ty.Le (t j) (t i)

def Models (edges : List Edge) (a b : List Nat) (t : Nat → Ty F) :=
  Bounds a b t ∧ Flow edges t

variable {edges : List Edge} {a b : List Nat} {i : Nat} {t : Nat → Ty F}

theorem upstream {roots : List Nat} {limit : Ty F} (flows : Flow edges t)
    (atRoots : ∀ j ∈ roots, Ty.Le (t j) limit) (r : Reached edges roots i) :
    Ty.Le (t i) limit := by
  induction r with
  | start h => exact atRoots _ h
  | step _ h ih => exact fun v hv => ih v (flows _ _ h v hv)

theorem empty (m : Models edges a b t) (left : Reached edges a i)
    (right : Reached edges b i) : Ty.Le (t i) Ty.never :=
  fun v hv => incompatible v (upstream m.2 m.1.literals left v hv)
    (upstream m.2 m.1.structures right v hv)

/-- The largest sets admitted by just these two families of head tests. -/
def largest (es : List Edge) (as' bs : List Nat) (j : Nat) : Ty F :=
  fun v => (Reached es as' j → scalar v) ∧ (Reached es bs j → structured v)

theorem model (es : List Edge) (as' bs : List Nat) :
    Models es as' bs (largest (F := F) es as' bs) := by
  refine ⟨⟨fun _ h _ hv => hv.1 (.start h), fun _ h _ hv => hv.2 (.start h)⟩, ?_⟩
  exact fun _ _ h _ hv => ⟨fun r => hv.1 (.step r h), fun r => hv.2 (.step r h)⟩

theorem greatest (m : Models edges a b t) (j : Nat) : Ty.Le (t j) (largest edges a b j) :=
  fun v hv => ⟨fun r => upstream m.2 m.1.literals r v hv,
               fun r => upstream m.2 m.1.structures r v hv⟩

/-- Completeness concerns only the head tests. An additional field or
payload check can force other inputs to be empty. -/
theorem forced_iff (es : List Edge) (as' bs : List Nat) (j : Nat) :
    (∀ u : Nat → Ty F, Models es as' bs u → Ty.Le (u j) Ty.never) ↔
    Reached es as' j ∧ Reached es bs j := by
  constructor
  · intro all
    have none := all _ (model es as' bs)
    constructor
    · apply Classical.byContradiction
      intro h
      exact none (.pair (.literal .unit) (.literal .unit))
        ⟨fun p => False.elim (h p), fun _ h => h⟩
    · apply Classical.byContradiction
      intro h
      exact none (.literal .unit) ⟨fun _ => trivial, fun p => False.elim (h p)⟩
  · exact fun h _ m => empty m h.1 h.2

/-- Check both backwards searches, restricted to the candidate slots. -/
def check (es : List Edge) (as' bs candidates found : List Nat) : Bool :=
  match SequenceSources.scan es (as'.length + es.length) as' [] with
  | none => false
  | some left => SequenceSources.check es bs (candidates.filter left.contains) found

theorem check_iff (es : List Edge) (as' bs candidates found : List Nat) :
    check es as' bs candidates found = true ↔
    ∀ j, j ∈ found ↔ j ∈ candidates ∧ Reached es as' j ∧ Reached es bs j := by
  obtain ⟨left,h,exactly⟩ := SequenceSources.complete es as'
  rw [check,h]
  simp only [SequenceSources.check_iff, List.mem_filter, List.contains_iff_mem,
    exactly, and_assoc, and_comm]

theorem check_forced (es : List Edge) (as' bs candidates found : List Nat) :
    check es as' bs candidates found = true ↔
    ∀ j, j ∈ found ↔ j ∈ candidates ∧
      ∀ u : Nat → Ty F, Models es as' bs u → Ty.Le (u j) Ty.never := by
  simp only [check_iff, forced_iff]

/-- A filter may drop any demand *on* an empty input. Preserve all edges
whose target is empty but whose supplier remains open. -/
def residual (es : List Edge) (found : List Nat) (drop : Edge → Bool) :=
  es.filter fun e => !(found.contains e.2 && drop e)

variable {candidates found : List Nat}

theorem residual_iff (ok : check edges a b candidates found = true) (drop : Edge → Bool) :
    Models edges a b t ↔
    Models (residual edges found drop) a b t ∧ (∀ j ∈ found, Ty.Le (t j) Ty.never) := by
  constructor
  · rintro m
    refine ⟨⟨m.1, fun i j h => m.2 i j (List.mem_filter.mp h).1⟩, ?_⟩
    exact fun j h => (((check_forced _ _ _ _ _).mp ok j).mp h).2 t m
  · rintro ⟨⟨bounds, flow⟩, none⟩
    refine ⟨bounds, fun i j h v hv => ?_⟩
    by_cases hit : j ∈ found
    · exact False.elim (none j hit v hv)
    · exact flow i j (List.mem_filter.mpr ⟨h, by simp [hit]⟩) v hv

theorem later (ok : check edges a b candidates found = true) (drop : Edge → Bool)
    (more : (Nat → Ty F) → Prop) :
    (∃ u, Models edges a b u ∧ more u) ↔
    ∃ u, (Models (residual edges found drop) a b u ∧
      ∀ j ∈ found, Ty.Le (u j) Ty.never) ∧ more u :=
  exists_congr fun _ => and_congr_left' (residual_iff ok drop)

theorem rejected (ok : check edges a b candidates found = true) (hit : i ∈ found)
    (v : Value F) : ¬ ∃ u, Models edges a b u ∧ u i v := by
  rintro ⟨u,m,h⟩
  exact (((check_forced _ _ _ _ _).mp ok i).mp hit).2 u m v h

/-! A structured lower bound can have been saved before the annotation
gave the receiver a scalar upper bound. Each supplied value then has to
belong to its receiver as well as to the type of its source. -/

namespace Supplies

def Compatible (es : List Edge) (as' bs : List Nat) (lower : Nat → Ty F) :=
  ∃ u, Models es as' bs u ∧ ∀ j, Ty.Le (lower j) (u j)

theorem compatible_iff {lower : Nat → Ty F} :
    Compatible edges a b lower ↔
    ∀ j, (Reached edges a j → Ty.Le (lower j) scalar) ∧
         (Reached edges b j → Ty.Le (lower j) structured) := by
  constructor
  · rintro ⟨_,m,le⟩ j
    exact ⟨fun r v h => (greatest m j v (le j v h)).1 r,
           fun r v h => (greatest m j v (le j v h)).2 r⟩
  · intro h
    exact ⟨largest edges a b, model ..,
      fun j v hv => ⟨fun r => (h j).1 r v hv, fun r => (h j).2 r v hv⟩⟩

/-- Only the presence of a structured value at each listed port is
assumed. Other ports have no lower bound in this test. -/
def values (sources : List Nat) (j : Nat) : Ty F :=
  fun v => j ∈ sources ∧ structured v

theorem values_iff (F : Type) (sources : List Nat) :
    Compatible edges a b (values (F := F) sources) ↔
      ∀ j ∈ sources, ¬ Reached edges a j := by
  rw [compatible_iff]
  constructor
  · intro h j m r
    have contra := (h j).1 r (.pair (.literal .unit) (.literal .unit))
      ⟨m,fun v => v⟩
    exact contra
  · intro safe j
    exact ⟨fun r _ hv => False.elim (safe _ hv.1 r),fun _ _ hv => hv.2⟩

def check (es : List Edge) (as' sources : List Nat) (conflict : Bool) : Bool :=
  conflict == !SequenceSources.check es as' sources []

theorem check_iff (F : Type) (es : List Edge) (as' bs sources : List Nat) (conflict : Bool) :
    check es as' sources conflict = true ↔
      (conflict = false ↔ Compatible es as' bs (values (F := F) sources)) := by
  have h : SequenceSources.check es as' sources [] = true ↔
      ∀ j ∈ sources, ¬ Reached es as' j := by
    rw [SequenceSources.check_iff]
    simp [and_comm]
  rw [check, beq_iff_eq, values_iff, ← h]
  cases conflict <;> cases SequenceSources.check es as' sources [] <;> decide

end Supplies

end Yulang.DisjointInputs
