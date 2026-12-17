import Yulang.QualifiedSession
import Std.Data.HashMap.Lemmas

/-! Compress formulas before the caller is known. Only retain a new
formula if propagation strictly reduces its existential slot count.
The equivalence is pointwise for every assignment, including all method
premises, unrelated outer slots, result types and result rows. -/
namespace Yulang.UnifiedInference.QualifiedSession

open DictionaryParameters
open InfiniteOperationalCorrespondence (CoreComp)
open RecursiveEffects (Scheme)
open Roles (Impl)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]

def compress (s : Scheme Key (Fin n) α) : Scheme Key (Fin n) α :=
  let count := Projection.locals s
  if count = 0 then s else
    let q := Projection.propagate s
    if Projection.locals q < count then q else s

theorem slots_le (s : Scheme Key (Fin n) α) :
    Projection.locals (compress s) ≤ Projection.locals s := by
  unfold compress
  dsimp
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_of_lt (by assumption)
    · exact Nat.le_refl _

theorem compress_exact (s : Scheme Key (Fin n) α) (ρ : α → CoreComp n Key) (c : CoreComp n Key) :
    Instance (compress s) ρ c ↔ Instance s ρ c := by
  unfold compress
  dsimp
  split
  · rfl
  · split
    · unfold Instance
      exact Projection.propagate_exact s _
    · rfl

-- The declaration identity is a hash, never the equality test.
local instance : Hashable Impl := ⟨fun i => hash i.key⟩

private def store {β : Type 1} (f : Impl → β) (keys : List Impl) (acc : Std.HashMap Impl β) :=
  keys.foldl (fun m i => m.insert i (f i)) acc

private theorem stored {β : Type 1} (f : Impl → β) (keys : List Impl)
    (acc : Std.HashMap Impl β) (i : Impl) :
    (store f keys acc)[i]? = if i ∈ keys then some (f i) else acc[i]? := by
  induction keys generalizing acc with
  | nil => simp [store]
  | cons j js ih =>
    rw [show store f (j :: js) acc = store f js (acc.insert j (f j)) from rfl, ih]
    by_cases eq : j = i
    · subst j; simp
    · simp [eq, Ne.symm eq, Std.HashMap.getElem?_insert]

/-- A hit includes a stored absence. A miss falls back to the original
query and compression, so a partial table is correct as well. -/
def freeze (xs : List Impl) (methods : Schemes n Key α) : Schemes n Key α :=
  let query := fun i => (methods i).map compress
  let table := store query xs ∅
  fun i => match table[i]? with
    | some value => value
    | none => query i

theorem freeze_eq (xs : List Impl) (methods : Schemes n Key α) (i : Impl) :
    freeze xs methods i = (methods i).map compress := by
  unfold freeze
  dsimp
  rw [stored]
  by_cases h : i ∈ xs <;> simp [h]

/-- Preparing a prefix and a suffix keeps the complete method selection
domain. The caller may instantiate these methods at many different goals. -/
def publish (cut : Nat) (δ : Decls n Key Atom) (s : QualifiedExecution.Scheme n Key α) :
    QualifiedExecution.Scheme n Key α :=
  let parts := chunks cut δ.library.cores
  ⟨s.requires, freeze (parts.1 ++ parts.2) s.methods, compress s.result⟩

theorem method_eq (cut : Nat) (δ : Decls n Key Atom) (s : QualifiedExecution.Scheme n Key α)
    (i : Impl) :
    (publish cut δ s).methods i = (s.methods i).map compress :=
  freeze_eq _ _ _

theorem clause_iff (cut : Nat) (δ : Decls n Key Atom) (s : QualifiedExecution.Scheme n Key α)
    (σ : Assignment n Key α) (g : Roles.Goal) :
    Clause δ σ (publish cut δ s).methods g ↔ Clause δ σ s.methods g := by
  unfold Clause
  simp only [method_eq]
  constructor
  · rintro ⟨decl, visible, hit, unique, assoc, row, q, found, typed⟩
    obtain ⟨body, old, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨decl, visible, hit, unique, assoc, row, body, old, (compress_exact _ _ _).mp typed⟩
  · rintro ⟨decl, visible, hit, unique, assoc, row, body, old, typed⟩
    exact ⟨decl, visible, hit, unique, assoc, row, compress body,
      by rw [old]; rfl, (compress_exact _ _ _).mpr typed⟩

theorem instance_iff (cut : Nat) (δ : Decls n Key Atom) (s : QualifiedExecution.Scheme n Key α)
    (σ : Assignment n Key α) (c : CoreComp n Key) :
    QualifiedExecution.Instance δ (publish cut δ s) σ c ↔ QualifiedExecution.Instance δ s σ c :=
  and_congr (forall_congr' fun g => imp_congr_right fun _ => clause_iff cut δ s σ g)
    (compress_exact s.result _ c)

end Yulang.UnifiedInference.QualifiedSession
