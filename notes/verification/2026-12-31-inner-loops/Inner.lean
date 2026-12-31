import Yulang.RegisterCalls

/-!
A checked scalar call inside a fold. The tuple is immutable while all
arguments for the next visit are evaluated, including a permutation.
A successful back edge must leave the ordinary call unchanged, including
its depth cost. Neither this obligation nor arithmetic lowering is proved
for the compiler here.
-/
namespace Yulang.RegisterCalls.Inner

abbrev Args (n : Nat) (W : Type) := Fin n → W

structure Body (n : Nat) (W : Type) where
  again : Args n W → Bool
  transfer : Args n W → Option (Args n W)
  result : Fin n

variable {n : Nat} {W V : Type} (b : Body n W)

-- The exit test also consumes a visit. Exhaustion and failed arithmetic
-- both decline the original call, without exporting any argument.
def attempt : Nat → Args n W → Option W
  | 0, _ => none
  | fuel + 1, a =>
    if b.again a then (b.transfer a).bind (attempt fuel)
    else some (a b.result)

-- An unbounded derivation counts only successful tail transfers.
inductive Returns : Args n W → W → Nat → Prop where
  | exit (a) (done : b.again a = false) : Returns a (a b.result) 0
  | jump {a t y k} (more : b.again a = true) (next : b.transfer a = some t)
      (rest : Returns t y k) : Returns a y (k + 1)

theorem visits (fuel : Nat) (a : Args n W) (y : W)
    (ok : attempt b fuel a = some y) :
    ∃ k < fuel, Returns b a y k := by
  induction fuel generalizing a with
  | zero => cases ok
  | succ fuel ih =>
    cases h : b.again a with
    | false =>
      simp only [attempt, h, Bool.false_eq_true, ite_false, Option.some.injEq] at ok
      exact ⟨0, Nat.zero_lt_succ _, ok ▸ Returns.exit a h⟩
    | true =>
      cases e : b.transfer a with
      | none => simp [attempt, h, e] at ok
      | some t =>
        simp only [attempt, h, ite_true, e, Option.bind_some] at ok
        obtain ⟨k, lt, rest⟩ := ih t ok
        exact ⟨k + 1, Nat.succ_lt_succ lt, .jump h e rest⟩

variable {M : Type → Type} [Monad M] (call : Args n W → M V) (expand : W → V)

structure Valid : Prop where
  exit : ∀ a, b.again a = false → call a = pure (expand (a b.result))
  jump : ∀ a t, b.again a = true → b.transfer a = some t → call a = call t

theorem success (valid : Valid b call expand) (a : Args n W) (y : W)
    (ok : attempt b 1024 a = some y) :
    call a = pure (expand y) ∧ ∃ k ≤ 1023, Returns b a y k := by
  obtain ⟨k, lt, path⟩ := visits b 1024 a y ok
  refine ⟨?_, k, Nat.le_of_lt_succ lt, path⟩
  clear ok lt
  induction path with
  | exit a h => exact valid.exit a h
  | jump more next _ ih => exact (valid.jump _ _ more next).trans ih

variable [LawfulMonad M] {S T X : Type}

theorem before (valid : Valid b call expand) (a : Args n W) (k : V → M T) :
    (match attempt b 1024 a with
    | some y => k (expand y)
    | none => call a >>= k) = (call a >>= k) := by
  cases h : attempt b 1024 a with
  | none => rfl
  | some y => rw [(success b call expand valid a y h).1, pure_bind]

-- Each item receives fresh arguments and fresh fuel. The continuation
-- can use the accumulator on either side of the result. It need only
-- be pure when its own check succeeds.
variable (args : S → X → Args n W) (join : S → X → W → Option S)

def item (s : S) (x : X) : Option S :=
  (attempt b 1024 (args s x)).bind (join s x)

theorem fold (valid : Valid b call expand) (k : S → X → V → M S)
    (checked : ∀ s x y t, join s x y = some t → k s x (expand y) = pure t)
    (initial : S) (xs : List X) :
    let step := fun s x => call (args s x) >>= k s x
    (match xs.foldlM (item b args join) initial with
    | some final => pure final
    | none => xs.foldlM step initial) = xs.foldlM step initial := by
  intro step
  have sound : ∀ s x t, item b args join s x = some t → step s x = pure t := by
    intro s x t ok
    cases h : attempt b 1024 (args s x) with
    | none => simp [item, h] at ok
    | some y =>
      simp only [item, h, Option.bind_some] at ok
      unfold step
      rw [(success b call expand valid _ _ h).1, pure_bind]
      exact checked s x y t ok
  cases h : xs.foldlM (item b args join) initial with
  | none => rfl
  | some final =>
    have eq := checked_prefix (item b args join) step id sound xs [] initial final h
    simpa using eq.symm

#print axioms visits
#print axioms success
#print axioms before
#print axioms fold

end Yulang.RegisterCalls.Inner
