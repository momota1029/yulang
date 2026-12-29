import Yulang.ColumnOrigins

/-!
§3c.1, §4b.1. A free column need not have an exact origin to have a
unique layout on a *particular* call. Check all of its suppliers,
including the constant lower bound, in that application's environment.
A missing layout is not a scalar column. No row is sampled.
-/
namespace Yulang.ColumnApplications

open ColumnOrigins FoldColumns

variable {α : Type}

/-- The head must be present. An empty set of suppliers and a set
containing even one unknown layout both give no answer. -/
def agree [DecidableEq α] : List (Option α) → Option α
  | [] => none
  | x :: rest => if rest.all (· == x) then x else none

variable [DecidableEq α]

theorem agree_iff (xs : List (Option α)) (a : α) :
    agree xs = some a ↔ xs ≠ [] ∧ ∀ b ∈ xs, b = some a := by
  cases xs with
  | nil => simp [agree]
  | cons x xs =>
    simp only [agree, List.all_eq_true, beq_iff_eq, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, List.forall_mem_cons]
    split
    · rename_i all
      exact ⟨fun eq => ⟨eq, fun y hy => (all y hy).trans eq⟩, And.left⟩
    · rename_i notAll
      exact ⟨fun h => by contradiction,
        fun h => (notAll (fun y hy => (h.2 y hy).trans h.1.symm)).elim⟩

/-- Summarize the rigid part separately. If a rigid source exists it
contributes one entry, even when its layout is unknown. -/
def specialize (ids : List Nat) (rigid : Bool) (base : Option α)
    (env : Nat → Option α) : Option α :=
  agree ((if rigid then [base] else []) ++ ids.map env)

theorem specialize_iff (ids : List Nat) (rigid : Bool) (base : Option α)
    (env : Nat → Option α) (a : α) :
    specialize ids rigid base env = some a ↔
      (rigid = true ∨ ∃ i, i ∈ ids) ∧
      (rigid = true → base = some a) ∧ (∀ i ∈ ids, env i = some a) := by
  cases rigid <;> cases ids <;>
    simp [specialize, agree_iff]

/-- The physical suppliers are read directly from the graph. Different
paths can lead to the same variable or constant. -/
def Uniform (q : Query) (fixed env : Nat → Option α) (a : α) : Prop :=
  ((∃ p, Rigid q p) ∨ ∃ i, From q i) ∧
  (∀ p, Rigid q p → fixed p = some a) ∧
  (∀ i, From q i → env i = some a)

/-- A nonempty rigid group can be replaced by one layout exactly when
every member of that group has that layout. -/
def Summary (q : Query) (fixed : Nat → Option α) (base : Option α) : Prop :=
  (∃ p, Rigid q p) → ∀ a, base = some a ↔ ∀ p, Rigid q p → fixed p = some a

variable {q : Query} {ids : List Nat} {rigid : Bool} {picked : Option Nat}
  {fixed : Nat → Option α} {base : Option α}

/-- One way to discharge the summary premise without knowing the order
or the multiplicity of the rigid producers. -/
theorem summary_of_list (ports : List Nat) (sources : ∀ p, p ∈ ports ↔ Rigid q p) :
    Summary q fixed (agree (ports.map fixed)) := by
  rintro ⟨p, hp⟩ a
  rw [agree_iff]
  have nonempty : ports.map fixed ≠ [] := by
    have mem := List.mem_map_of_mem (f := fixed) ((sources p).mpr hp)
    exact List.ne_nil_of_mem mem
  simp [nonempty, sources]

theorem checked_iff (ok : check q ids rigid picked = true)
    (pin : Summary q fixed base) (env : Nat → Option α) (a : α) :
    specialize ids rigid base env = some a ↔ Uniform q fixed env a := by
  obtain ⟨inputs, constants, _⟩ := (check_iff q ids rigid picked).mp ok
  rw [specialize_iff, Uniform]
  simp only [inputs, constants]
  by_cases haveRigid : ∃ p, Rigid q p
  · simp only [haveRigid, true_implies, pin haveRigid]
  · have empty : ∀ p, Rigid q p → fixed p = some a :=
      fun p hp => (haveRigid ⟨p,hp⟩).elim
    simp [haveRigid]
    exact fun _ _ _ => empty

theorem none_iff (ok : check q ids rigid picked = true)
    (pin : Summary q fixed base) (env : Nat → Option α) :
    specialize ids rigid base env = none ↔ ¬ ∃ a, Uniform q fixed env a := by
  simp only [← checked_iff ok pin]
  cases specialize ids rigid base env <;> simp

section Total

variable {fixed env : Nat → Layout} {base : Option Layout}
  [DecidableEq Layout]

/-- With total information, the call-specific test says exactly that
the set of supplied layouts is a singleton. -/
theorem total_iff (ok : check q ids rigid picked = true)
    (pin : Summary q (some ∘ fixed) base) (x : Nat) :
    specialize ids rigid base (some ∘ env) = some (env x) ↔ Fits q fixed env x := by
  rw [checked_iff ok pin, Uniform]
  simp only [Function.comp_apply, Option.some.injEq]
  constructor
  · rintro ⟨has, pins, vars⟩ t
    constructor
    · rintro (⟨i, h, rfl⟩ | ⟨p, h, rfl⟩)
      · exact vars i h
      · exact pins p h
    · rintro rfl
      rcases has with ⟨p, h⟩ | ⟨i, h⟩
      · exact .inr ⟨p, h, pins p h⟩
      · exact .inl ⟨i, h, vars i h⟩
  · intro h
    refine ⟨?_, fun p hp => (h _).mp (.inr ⟨p, hp, rfl⟩),
      fun i hi => (h _).mp (.inl ⟨i, hi, rfl⟩)⟩
    rcases (h _).mpr rfl with ⟨i, hi, _⟩ | ⟨p, hp, _⟩
    · exact .inr ⟨i, hi⟩
    · exact .inl ⟨p, hp⟩

/-- An exact origin is precisely a source we may reuse *before*
observing any of the argument layouts. -/
theorem reusable_iff (ok : check q ids rigid picked = true)
    (pin : Summary q (some ∘ fixed) base) (x : Nat) :
    picked = some x ↔ ∀ values : Nat → Layout,
      specialize ids rigid base (some ∘ values) = some (values x) := by
  rw [ColumnOrigins.checked_iff ok fixed]
  exact forall_congr' fun _ => (total_iff ok pin x).symm

end Total

open MappedColumns

/-- A mapped result with its companion layout still attached. The tag
packet itself is arbitrary, including any recipe and payload. -/
abbrev Event (P β : Type) := P × ((s : Layout) × s.Row β)

def attach {P β : Type} (t : Layout) (r : P × t.Row β) : Event P β :=
  (r.1, ⟨t, r.2⟩)

def Possible (q : Query) (fixed env : Nat → Layout) (s : Layout) : Prop :=
  (∃ i, From q i ∧ env i = s) ∨ ∃ p, Rigid q p ∧ fixed p = s

def StoresAll (q : Query) (fixed env : Nat → Layout) (t : Layout) : Prop :=
  ∀ (P β : Type) (xs : List (Event P β)),
    (∀ v ∈ xs, Possible q fixed env v.2.1) →
    ∃ ys : List (P × t.Row β), (read t (store t ys)).map (attach t) = xs

/-- A mathematical witness for the converse, including empty nested
sequences. The selection algorithm never evaluates a callback. -/
def witness : (s : Layout) → s.Row Unit
  | .leaf => ()
  | .pair a b => (witness a, witness b)
  | .named _ t => ⟨witness t⟩
  | .rows _ => []

variable {fixed env : Nat → Layout} {t : Layout}

theorem stores_iff :
    StoresAll q fixed env t ↔ ∀ s, Possible q fixed env s → s = t := by
  constructor
  · intro stores s hs
    let v : Event Unit Unit := ((), ⟨s, witness s⟩)
    obtain ⟨ys, eq⟩ := stores Unit Unit [v] (by simpa [v] using hs)
    have mem : v ∈ (read t (store t ys)).map (attach t) := by simp [eq]
    obtain ⟨_, _, e⟩ := List.mem_map.mp mem
    exact congrArg (fun a : Event Unit Unit => a.2.1) e.symm
  · intro only P β xs valid
    simp only [read_store]
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons v vs ih =>
      rcases v with ⟨p, s, r⟩
      obtain ⟨ys, eq⟩ := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))
      have same : s = t := only _ (valid _ List.mem_cons_self)
      subst s
      exact ⟨(p,r) :: ys, by simp [attach, eq]⟩

/-- The nonempty premise rules out a vacuous guarantee for an
unconstrained output. The actual trace is allowed to be empty. -/
theorem storage_iff [DecidableEq Layout] {base : Option Layout}
    (ok : check q ids rigid picked = true)
    (pin : Summary q (some ∘ fixed) base) :
    specialize ids rigid base (some ∘ env) = some t ↔
      (∃ s, Possible q fixed env s) ∧ StoresAll q fixed env t := by
  rw [checked_iff ok pin, Uniform, stores_iff]
  simp only [Function.comp_apply, Option.some.injEq]
  constructor
  · rintro ⟨has, pins, vars⟩
    constructor
    · rcases has with ⟨p, h⟩ | ⟨i, h⟩
      · exact ⟨_, .inr ⟨p, h, rfl⟩⟩
      · exact ⟨_, .inl ⟨i, h, rfl⟩⟩
    · rintro s (⟨i, h, rfl⟩ | ⟨p, h, rfl⟩)
      · exact vars i h
      · exact pins p h
  · rintro ⟨⟨_, has⟩, only⟩
    refine ⟨?_, fun p hp => only _ (.inr ⟨p, hp, rfl⟩),
      fun i hi => only _ (.inl ⟨i, hi, rfl⟩)⟩
    rcases has with ⟨i, hi, _⟩ | ⟨p, hp, _⟩
    · exact .inr ⟨i, hi⟩
    · exact .inl ⟨p, hp⟩

-- Two input ids cannot be identified before the application.
-- They can agree on one call and disagree or be unknown on another.
example : select [7,8] false = none ∧
    specialize [7,8] false none (fun _ => some 3) = some 3 ∧
    specialize [7,8] false none (fun i => some i) = none ∧
    specialize [7,8] false none (fun i => if i = 7 then some 3 else none) = none := by
  decide +kernel

end Yulang.ColumnApplications
