import Std

/-!
A checked unary map produces signed machine-word pairs before the fold
starts. The VM must justify the callback check (including arithmetic,
depth and protection) and its representation of the stored words.

Run from the repository root:
```sh
cd lean
lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-map-construction/Pairs.lean
```
-/
namespace Yulang.Pairs

abbrev Words := Int64 × Int64

def decode (w : Words) : Int × Int := (w.1.toInt, w.2.toInt)

variable {I S : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
variable (check : I → Option Words) (call : I → M (Int × Int))

/-- Only accepted steps must agree with a pure return. -/
theorem produced (agree : ∀ i w, check i = some w → call i = pure (decode w))
    (xs : List I) (rows : List Words) (ok : xs.mapM check = some rows) :
    xs.mapM call = pure (rows.map decode) := by
  induction xs generalizing rows with
  | nil =>
    simp at ok
    subst rows
    simp
  | cons x xs ih =>
    cases hx : check x with
    | none => simp [List.mapM_cons, hx] at ok
    | some w =>
      cases rest : xs.mapM check with
      | none => simp [List.mapM_cons, hx, rest] at ok
      | some ws =>
        simp [List.mapM_cons, hx, rest] at ok
        subst rows
        simp [List.mapM_cons, agree x w hx, ih ws rest]

/-- The exclusive end counts rows from the beginning of storage. -/
def window {A : Type} (start stop : Nat) (xs : List A) :=
  (xs.take stop).drop start

/-- Even if only a slice is consumed, the entire map runs first. Any
failed check replays the ordinary map from its first input. Folding the
borrowed words preserves the order and effects of the consumer. -/
theorem publish (agree : ∀ i w, check i = some w → call i = pure (decode w))
    (xs : List I) (start stop : Nat) (step : S → Int × Int → M S) (seed : S) :
    let ordinary := xs.mapM call >>= fun ys => (window start stop ys).foldlM step seed
    (match xs.mapM check with
    | none => ordinary
    | some rows => (window start stop rows).foldlM (fun s w => step s (decode w)) seed)
      = ordinary := by
  dsimp only
  cases ok : xs.mapM check with
  | none => rfl
  | some rows =>
    rw [produced check call agree xs rows ok, pure_bind]
    simp only [window, ← List.map_take, ← List.map_drop, List.foldlM_map]

#print axioms produced
#print axioms publish

end Yulang.Pairs
