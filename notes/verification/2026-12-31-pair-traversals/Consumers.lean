import Std

/-!
The input consists of the visible rows of an already evaluated list.
An accepted step must account for every observable operation, including
arithmetic, call depth and protection. The VM must establish this premise
and the correspondence between its storage and the rows.

Run from the repository root:
```sh
cd lean
lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-pair-traversals/Consumers.lean
```
-/
namespace Yulang.PairConsumers

abbrev Row := Int64 × Int64

def decode (r : Row) : Int × Int := (r.1.toInt, r.2.toInt)

variable {W S : Type} {M : Type → Type} [Monad M] [LawfulMonad M]

/-- The accumulator can have its own private representation. Only successful
checks constrain the callback, and steps need not commute or associate. -/
theorem completed (expand : W → S) (check : W → Row → Option W)
    (call : S → Int × Int → M S)
    (agree : ∀ w r t, check w r = some t → call (expand w) (decode r) = pure (expand t))
    (rows : List Row) (seed out : W) (ok : rows.foldlM check seed = some out) :
    (rows.map decode).foldlM call (expand seed) = pure (expand out) := by
  induction rows generalizing seed with
  | nil =>
    change some seed = some out at ok
    cases ok
    rfl
  | cons r rows ih =>
    rw [List.foldlM_cons] at ok
    cases hit : check seed r with
    | none => simp [hit] at ok
    | some t =>
      simp only [hit, Option.bind_eq_bind, Option.bind_some] at ok
      rw [List.map_cons, List.foldlM_cons, agree _ _ _ hit, pure_bind]
      exact ih t ok

/-- Even one failed check after an arbitrary accepted prefix leaves no
private state to publish. This also applies to a map's output prefix. -/
theorem declined (check : W → Row → Option W) (seed current : W)
    (front rest : List Row) (r : Row)
    (reached : front.foldlM check seed = some current) (miss : check current r = none) :
    (front ++ r :: rest).foldlM check seed = none := by
  rw [List.foldlM_append, reached]
  simp [List.foldlM_cons, miss]

/-- On a miss even the successful prefix is discarded. The ordinary fold
starts with its original seed and the first row. -/
theorem fold (expand : W → S) (check : W → Row → Option W)
    (call : S → Int × Int → M S)
    (agree : ∀ w r t, check w r = some t → call (expand w) (decode r) = pure (expand t))
    (rows : List Row) (seed : W) :
    let ordinary := (rows.map decode).foldlM call (expand seed)
    (match rows.foldlM check seed with
    | some out => pure (expand out)
    | none => ordinary) = ordinary := by
  dsimp only
  cases ok : rows.foldlM check seed with
  | none => rfl
  | some out => exact (completed expand check call agree rows seed out ok).symm

/-- Map is the same ordered fold with a private output list. The result
may be a scalar, another pair, or any value decoded by expand. -/
theorem map (expand : W → S) (check : Row → Option W) (call : Int × Int → M S)
    (agree : ∀ r t, check r = some t → call (decode r) = pure (expand t))
    (rows : List Row) :
    let ordinary := (rows.map decode).mapM call
    (match rows.mapM check with
    | some out => pure (out.map expand)
    | none => ordinary) = ordinary := by
  dsimp only
  cases ok : rows.mapM check with
  | none => rfl
  | some out =>
    rw [List.mapM_eq_reverse_foldlM_cons] at ok
    obtain ⟨acc, done, rfl⟩ := Option.map_eq_some_iff.mp ok
    have result := completed (List.map expand)
      (fun xs r => (· :: xs) <$> check r) (fun ys x => (· :: ys) <$> call x)
      (by
        intro xs r zs hit
        obtain ⟨t, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
        simp [agree r t ok])
      rows [] acc done
    simp only [List.map_nil] at result
    simp only [List.mapM_eq_reverse_foldlM_cons, List.map_reverse, result, map_pure]

#print axioms completed
#print axioms declined
#print axioms fold
#print axioms map

end Yulang.PairConsumers
