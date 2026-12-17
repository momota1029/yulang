import Yulang.GroupedDispatch

/-!
# Dictionary slots behind a value binding

A partial application can discharge just the first of two open demands.
The remaining slot zero of the binding can refer to slot **one** of the
original definition. Two fields may also contain different uses of the
same function. A destination therefore consists of its position in the
stored value and the original slot number. Paths can encode fields, tuple
indices and names of captured arguments. They do not inspect the payload.

The frontend supplies the association from occurrences to positions.
These theorems prove that indexing this association once and reopening
one part of the value sends exactly the intended keys. The correspondence
of a position to the actual closure is checked by StoredReplay for the
construction fragment. Arbitrary effectful initializers remain outside it.
-/
namespace Yulang.UnifiedInference.StoredDispatch

open GroupedDispatch
open Fresh (Base)

variable {α : Type} [DecidableEq α]

structure Entry (α : Type) where
  path : List α
  old : Nat
  current : Nat

abbrev Plan (α : Type) := List (Entry α)
abbrev Index (α : Type) := List α → Routes

def index (program : Plan α) : Index α :=
  program.foldr (fun e acc path =>
    if path = e.path then (e.old,e.current) :: acc path else acc path) (fun _ => [])

theorem exact_entry (program : Plan α) (path : List α) (dst src : Nat) :
    (dst,src) ∈ index program path ↔ ⟨path,dst,src⟩ ∈ program := by
  induction program with
  | nil => simp [index]
  | cons e es ih =>
    obtain ⟨where_, old, current⟩ := e
    simp only [index,List.foldr_cons] at ih ⊢
    by_cases h : path = where_
    · subst where_
      simp [ih]
    · simp [h,ih]

/-- A single consumed input may produce many distinct uses of a dictionary.
Each original slot at a given occurrence has only one source. -/
def Unambiguous (p : Plan α) := (p.map (fun e => (e.path,e.old))).Nodup

theorem unique {p : Plan α} (ok : Unambiguous p) (path : List α) :
    ((index p path).map Prod.fst).Nodup := by
  induction p with
  | nil => simp [index]
  | cons e es ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp ok
    by_cases h : path = e.path
    · subst path
      change ((if e.path = e.path then (e.old,e.current) :: index es e.path else
        index es e.path).map Prod.fst).Nodup
      rw [ite_eq_left rfl, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih tail⟩
      intro invalid
      obtain ⟨⟨i,j⟩, edge, eq⟩ := List.mem_map.mp invalid
      change i = e.old at eq
      subst i
      exact first (List.mem_map.mpr ⟨_, (exact_entry es e.path e.old j).mp edge,rfl⟩)
    · change ((if path = e.path then (e.old,e.current) :: index es path else
        index es path).map Prod.fst).Nodup
      rw [ite_eq_right h]
      exact ih tail

/-- A missing destination keeps its old choice, even if a sibling
with the same slot number did receive a new dictionary. -/
theorem absent {p : Plan α} {path : List α} {dst : Nat}
    (none : ∀ src, Entry.mk path dst src ∉ p) (keys defaults : Slots) :
    receive (send keys (index p path)) defaults dst = defaults dst := by
  apply unrelated
  intro h
  obtain ⟨⟨i,j⟩, edge, eq⟩ := List.mem_map.mp h
  change i = dst at eq
  subst i
  exact none j ((exact_entry p path dst j).mp edge)

theorem reopen {p : Plan α} {path : List α} {dst src i : Nat} {b : Base}
    {start keys : Slots} (ok : Unambiguous p) (edge : Entry.mk path dst src ∈ p)
    (route : Route start i keys src) (selected : start i = some b)
    (fallback defaults : Slots) :
    Route start i (invoke (capture keys (index p path)) fallback defaults) dst :=
  route.capture_at selected (unique ok path) ((exact_entry p path dst src).mpr edge)
    fallback defaults

/-- Another binding can solve or reorder more slots. Compose the two
partial maps without altering the target paths or their old indices. -/
def rename (ρ : Nat → Option Nat) (p : Plan α) : Plan α :=
  p.filterMap fun e => (ρ e.current).map fun j => { e with current := j }

omit [DecidableEq α] in
theorem rename_entry (ρ : Nat → Option Nat) (p : Plan α)
    (path : List α) (old next : Nat) :
    Entry.mk path old next ∈ rename ρ p ↔
      ∃ i, Entry.mk path old i ∈ p ∧ ρ i = some next := by
  rw [rename, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q,d,i⟩, mem, h⟩
    change (ρ i).map _ = _ at h
    cases val : ρ i with
    | none => simp [val] at h
    | some j =>
      simp only [val,Option.map_some] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨i,mem,val⟩
  · rintro ⟨i,mem,h⟩
    exact ⟨_,mem,by simp [h]⟩

omit [DecidableEq α] in
theorem rename_unique {p : Plan α} (ρ : Nat → Option Nat) (ok : Unambiguous p) :
    Unambiguous (rename ρ p) := by
  induction p with
  | nil => simp [Unambiguous,rename]
  | cons e p ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    have tail := ih rest
    cases val : ρ e.current with
    | none => simpa [rename,val] using tail
    | some j =>
      have head : (e.path,e.old) ∉ (rename ρ p).map (fun u => (u.path,u.old)) := by
        intro h
        obtain ⟨⟨q,d,i⟩,mem,h⟩ := List.mem_map.mp h
        obtain ⟨k,origin,_⟩ := (rename_entry ρ p q d i).mp mem
        exact fresh (List.mem_map.mpr ⟨_, origin,h⟩)
      simp [Unambiguous, rename, val] at tail head ⊢
      exact ⟨head,tail⟩

/-- Pattern binding computes a plan for each bound value. The field can
also be the index of an element or the name of a captured variable.
Renumbering happens *after* the projection, independently per binder. -/
def select (field : α) (p : Plan α) : Plan α :=
  p.filterMap fun e => match e.path with
    | [] => none
    | k::tail => if k = field then some {e with path := tail} else none

theorem select_entry (p : Plan α) (field : α) (path : List α) (old i : Nat) :
    Entry.mk path old i ∈ select field p ↔ Entry.mk (field :: path) old i ∈ p := by
  rw [select, List.mem_filterMap]
  constructor
  · rintro ⟨⟨_ | ⟨k,tail⟩,d,j⟩,mem,h⟩
    · contradiction
    · by_cases same : k = field
      · simp [same] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact same ▸ mem
      · simp [same] at h
  · intro mem
    exact ⟨_,mem,by simp⟩

theorem select_unique {p : Plan α} (ok : Unambiguous p) (field : α) :
    Unambiguous (select field p) := by
  induction p with
  | nil => simp [Unambiguous,select]
  | cons e p ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    have tail := ih rest
    obtain ⟨_ | ⟨k,path⟩,old,i⟩ := e
    · simpa [select] using tail
    by_cases same : k = field
    · subst k
      have head : (path,old) ∉ (select field p).map (fun e => (e.path,e.old)) := by
        intro invalid
        obtain ⟨⟨q,d,j⟩,mem,h⟩ := List.mem_map.mp invalid
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact fresh (List.mem_map.mpr ⟨_,(select_entry p field _ _ _).mp mem,rfl⟩)
      simp [Unambiguous,select] at tail head ⊢
      exact ⟨head,tail⟩
    · simpa [select,same] using tail

theorem reopen_projection {p : Plan α} {field : α} {path : List α}
    {dst raw src i : Nat} {b : Base} {start keys : Slots} {ρ : Nat → Option Nat}
    (ok : Unambiguous p) (edge : Entry.mk (field::path) dst raw ∈ p)
    (bound : ρ raw = some src) (route : Route start i keys src)
    (selected : start i = some b) (fallback defaults : Slots) :
    Route start i
      (invoke (capture keys (index (rename ρ (select field p)) path)) fallback defaults) dst :=
  reopen (rename_unique ρ (select_unique ok field))
    ((rename_entry ..).mpr ⟨_, (select_entry ..).mpr edge, bound⟩)
    route selected fallback defaults

end Yulang.UnifiedInference.StoredDispatch
