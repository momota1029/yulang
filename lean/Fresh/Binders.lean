import Std

/-! §2.1 and §3b. After resolving visible names or the binders on
    one pattern path, a repeated key is an error. Product patterns
    inspect a single already evaluated subject. -/
namespace Fresh.Binders
variable {K V : Type} [DecidableEq K]

def add (seen : K → Bool) (x : K) := fun y => decide (y = x) || seen y

/-- Report the first repeated key and count membership queries. -/
def scan (seen : K → Bool) : List K → Option K × Nat
  | [] => (none, 0)
  | x :: xs =>
    if seen x then (some x, 1) else
    let next := scan (add seen x) xs
    (next.1, next.2 + 1)

theorem queries (seen : K → Bool) (xs : List K) :
    (scan seen xs).2 ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan, List.length_cons]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem exact_scan (seen : K → Bool) (xs : List K) :
    (scan seen xs).1 = none ↔ xs.Nodup ∧ ∀ k ∈ xs, seen k = false := by
  induction xs generalizing seen with
  | nil => simp [scan]
  | cons x xs ih =>
    cases h : seen x
    · simp [scan, h, ih, add, List.nodup_cons]
      constructor
      · rintro ⟨d,f⟩
        exact ⟨⟨fun m => (f x m).1 rfl, d⟩, fun k m => (f k m).2⟩
      · rintro ⟨⟨fresh,d⟩,f⟩
        exact ⟨d, fun k m => ⟨fun e => fresh (e ▸ m), f k m⟩⟩
    · simp [scan, h]

/-- Only exported bindings contribute a key. A private rebinding
    cannot mask an earlier exported name from this check. -/
def exports (key : V → Option K) (decls : List V) :=
  scan (fun _ => false) (decls.filterMap key)

theorem exports_exact (key : V → Option K) (decls : List V) :
    (exports key decls).1 = none ↔ (decls.filterMap key).Nodup := by
  simp [exports, exact_scan]

theorem exports_cost (key : V → Option K) (decls : List V) :
    (exports key decls).2 ≤ decls.length :=
  Nat.le_trans (queries _ _) (List.length_filterMap_le _ _)

/-- A product is a conjunction on one subject. A projection may
    reject a shape, for instance a missing required field. -/
inductive Plan (K V : Type)
  | skip
  | bind (k : K)
  | focus (project : V → Option V) (rest : Plan K V)
  | both (left right : Plan K V)

namespace Plan
def keys : Plan K V → List K
  | .skip => []
  | .bind k => [k]
  | .focus _ p => p.keys
  | .both p q => p.keys ++ q.keys

def matchesAt : Plan K V → V → Option (List (K × V))
  | .skip, _ => some []
  | .bind k, v => some [(k, v)]
  | .focus get p, v => (get v).bind p.matchesAt
  | .both p q, v => do
    let a ← p.matchesAt v
    let b ← q.matchesAt v
    return a ++ b

/-- Emit bindings into one accumulator, in left-to-right order.
    No append or copy of the accumulated prefix is necessary. -/
def emit : Plan K V → V → List (K × V) → Option (List (K × V))
  | .skip, _, acc => some acc
  | .bind k, v, acc => some ((k,v)::acc)
  | .focus get p, v, acc => (get v).bind fun w => p.emit w acc
  | .both p q, v, acc => (p.emit v acc).bind (q.emit v)

omit [DecidableEq K] in
theorem emitted (p : Plan K V) (v : V) (acc) :
    p.emit v acc = (p.matchesAt v).map (fun bs => bs.reverse ++ acc) := by
  induction p generalizing v acc with
  | skip | bind => simp [emit, matchesAt]
  | focus get p ih => cases h : get v <;> simp [emit, matchesAt, h, ih]
  | both p q ih jh =>
    cases h : p.matchesAt v <;> cases g : q.matchesAt v <;>
      simp [emit, matchesAt, ih, jh, h, g]

omit [DecidableEq K] in
theorem domains (p : Plan K V) (v : V) (bs) (h : p.matchesAt v = some bs) :
    bs.map Prod.fst = p.keys := by
  induction p generalizing v bs with
  | skip | bind => simp [matchesAt] at h; subst bs; rfl
  | focus get p ih =>
    cases eq : get v <;> simp [matchesAt, eq] at h
    exact ih _ _ h
  | both p q ih jh =>
    cases eq : p.matchesAt v <;> cases eq' : q.matchesAt v <;>
      simp [matchesAt, eq, eq'] at h
    subst bs
    simp [keys, ih _ _ eq, jh _ _ eq']

def checked (p : Plan K V) (v : V) : Option (List (K × V)) :=
  if (scan (fun _ => false) p.keys).1 = none then
    (p.emit v []).map List.reverse
  else none

theorem exact_binding (p : Plan K V) (v : V) (bs) :
    p.checked v = some bs ↔ p.matchesAt v = some bs ∧ (bs.map Prod.fst).Nodup := by
  have ok : (scan (fun _ => false) p.keys).1 = none ↔ p.keys.Nodup := by
    simp [exact_scan]
  cases e : p.matchesAt v with
  | none => simp [checked, emitted, e]
  | some xs =>
    have keys := domains p v xs e
    simp only [checked, emitted, e, List.append_nil, Option.map_some, List.reverse_reverse]
    by_cases h : (scan (fun _ => false) p.keys).1 = none
    · simp only [h, ↓reduceIte, Option.some.injEq]
      exact ⟨fun eq => ⟨eq, eq ▸ (keys.symm ▸ ok.mp h : (xs.map Prod.fst).Nodup)⟩, And.left⟩
    · simp only [h, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, d⟩
      exact h (ok.mpr (keys ▸ d))

/-- The module linker assigns one initializer position to the projections
    of an already checked subject. The second component of the key selects
    the projection even when several names share that position. -/
def slots (i : Nat) (bs : List (K × V)) :=
  bs.map fun b => ((i, b.1), b.2)

theorem slots_lookup (i j : Nat) (k : K) (bs : List (K × V)) :
    (slots i bs).lookup (j, k) = if j = i then bs.lookup k else none := by
  induction bs with
  | nil => simp [slots]
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    have same : ((j, k) == (i, x)) = (decide (j = i) && (k == x)) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [slots, List.map_cons, List.lookup] at ih ⊢
    rw [ih, same]
    by_cases h : j = i <;> simp [h]

theorem linked_exact (p : Plan K V) (v : V) (bs) (i : Nat) (h : p.checked v = some bs) :
    p.matchesAt v = some bs ∧ (bs.map Prod.fst).Nodup ∧
      ∀ j k, (slots i bs).lookup (j, k) = if j = i then bs.lookup k else none := by
  obtain ⟨matched, distinct⟩ := (exact_binding p v bs).mp h
  exact ⟨matched, distinct, fun j k => slots_lookup i j k bs⟩

end Plan
end Fresh.Binders
