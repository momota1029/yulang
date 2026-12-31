import Yulang.OrderedTree

/-!
Pure scalar orders only. The tree and the two tests are those of §8.5.
A successful comparison returns a direction in the dictionary's order.
The implementation must still justify the representation checks, depth
budget, comparator purity and translation of each accepted callback.

From the repository root:
```sh
set -e
cd lean
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
mkdir "$out/Yulang"
lean --trust=0 -o "$out/Yulang/OrderedTree.olean" Yulang/OrderedTree.lean
LEAN_PATH="$out" lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-map-lookups/Lookup.lean
```
-/
namespace Yulang.Lookup

open OrderedTree OrderedTree.Update

variable {K V S I : Type}
variable (lt : K → K → Bool) (cmp : K → K → Option Ordering)

def Agrees : Prop :=
  ∀ x y o, cmp x y = some o →
    o = if lt x y then .lt else if lt y x then .gt else .eq

variable (key : K) (hit : V → Option S) (miss : Unit → Option S)

/-- A dictionary miss invokes a branch. A failed check aborts the attempt.
Each visited tree, including the empty tree, costs one unit of fuel. -/
def walk : Nat → Tree K V → Option S
  | 0, _ => none
  | _ + 1, .empty => miss ()
  | fuel + 1, .node l x v r =>
    match cmp key x with
    | none => none
    | some .lt => walk fuel l
    | some .gt => walk fuel r
    | some .eq => hit v

def select : Option V → Option S
  | none => miss ()
  | some v => hit v

/-- No balance or sortedness assumption is needed to follow the same path. -/
theorem selected (valid : Agrees lt cmp) (fuel : Nat) (t : Tree K V) (z : S)
    (ok : walk cmp key hit miss fuel t = some z) :
    select hit miss (lookup lt key t) = some z := by
  induction fuel generalizing t with
  | zero => cases ok
  | succ fuel ih =>
    cases t with
    | empty => exact ok
    | node l x v r =>
      cases h : cmp key x with
      | none => simp [walk, h] at ok
      | some o =>
        rw [valid key x o h] at h
        by_cases hl : lt key x
        · simp [walk, h, hl] at ok
          simpa [lookup, hl] using ih l ok
        by_cases hr : lt x key
        · simp [walk, h, hl, hr] at ok
          simpa [lookup, hl, hr] using ih r ok
        simp [walk, h, hl, hr] at ok
        simpa [lookup, hl, hr, select] using ok

variable (t : Tree K V) (fuel : Nat)

namespace Memo

/-- A completed walk saves the value or a dictionary miss, before applying
either continuation. Failure to complete remains the outer none. -/
def probe (k : K) : Option (Option V) :=
  walk cmp k (fun v => some (some v)) (fun _ => some none) fuel t

abbrev Table (K V : Type) := Nat → Option (K × Option V)

def Valid (slots : Table K V) : Prop :=
  ∀ i k v, slots i = some (k, v) → probe cmp t fuel k = some v

theorem empty : Valid cmp t fuel (fun _ => none) := by
  intro i k v h
  cases h

variable [DecidableEq K] (slots : Table K V) (i : Nat) (k : K)

def get : Option (Option V) × Table K V :=
  let fresh (_ : Unit) : Option (Option V) × Table K V :=
    match probe cmp t fuel k with
    | none => (none, slots)
    | some v => (some v, fun j => if i = j then some (k, v) else slots j)
  match slots i with
  | some (stored, v) => if stored = k then (some v, slots) else fresh ()
  | none => fresh ()

/-- The slot index can be arbitrary at every access. With the same root,
comparison and budget, even a collision preserves the invariant. -/
theorem get_spec (ok : Valid cmp t fuel slots) :
    let result := get cmp t fuel slots i k
    result.1 = probe cmp t fuel k ∧ Valid cmp t fuel result.2 := by
  unfold get
  dsimp only
  split
  rename_i stored v present
  split
  · rename_i same
    subst stored
    exact ⟨(ok i k v present).symm, ok⟩
  all_goals
    cases done : probe cmp t fuel k with
    | none => exact ⟨rfl, ok⟩
    | some v =>
      refine ⟨rfl, ?_⟩
      intro j key value h
      by_cases eq : i = j
      · simp [eq] at h
        rw [← h.1, ← h.2]
        exact done
      · exact ok j key value (by simpa [eq] using h)

#print axioms empty
#print axioms get_spec

end Memo

variable (query : S → I → Option K)
variable (found : S → I → V → Option S) (absent : S → I → Unit → Option S)

def step (s : S) (x : I) : Option S :=
  (query s x).bind fun k => walk cmp k (found s x) (absent s x) fuel t

variable {M : Type → Type} [Monad M] [LawfulMonad M]

/-- Assume the accepted key and selected branch with a materialized lookup
agree with a pure return of the ordinary callback. On any failed check the
ordinary fold runs from the original seed, including all earlier items. -/
theorem publish (valid : Agrees lt cmp) (ordinary : S → I → M S)
    (entry : ∀ s x k y, query s x = some k →
      select (found s x) (absent s x) (lookup lt k t) = some y →
      ordinary s x = pure y)
    (seed : S) (xs : List I) :
    (match xs.foldlM (step cmp t fuel query found absent) seed with
    | none => xs.foldlM ordinary seed
    | some result => pure result) = xs.foldlM ordinary seed := by
  cases outcome : xs.foldlM (step cmp t fuel query found absent) seed with
  | none => rfl
  | some result =>
    induction xs generalizing seed with
    | nil =>
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at outcome
      subst seed
      rfl
    | cons x xs ih =>
      cases hk : query seed x with
      | none => simp [List.foldlM_cons, step, hk] at outcome
      | some k =>
        cases hw : walk cmp k (found seed x) (absent seed x) fuel t with
        | none => simp [List.foldlM_cons, step, hk, hw] at outcome
        | some y =>
          simp [List.foldlM_cons, step, hk, hw] at outcome
          have agrees := selected lt cmp k _ _ valid fuel t y hw
          rw [List.foldlM_cons, entry seed x k y hk agrees, pure_bind]
          exact ih y outcome

#print axioms selected
#print axioms publish

end Yulang.Lookup
