import Yulang.FoldChoice

/-!
# An unchanged callback in the first step of a fold (§3c.1, §5.4)

A record field can be rebuilt with extra copies of one declared check.
The identity below includes the callee and its captures, the live crossing,
permissions, credits and view flags. Equal identities must resolve to the
same protected invocation. A check denotes both endpoints and their module.

The model observes a field by calling it. Recovering identities from Rust
values, proving repeated conversions idempotent, and implementing storage
are separate obligations. Equal lists need no collapse of conversions.
-/
namespace Yulang.FoldCallback

variable {K C I O A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

structure Field (K C : Type) where
  key : K
  checks : List C

/-- Repetition must preserve the whole computation, including effects. -/
def Repeatable (test : A → C → m A) :=
  ∀ c x, (test x c >>= fun y => test y c) = test x c

private theorem collapse (test : A → C → m A) (ok : Repeatable test)
    {cs : List C} {c : C} (nonempty : cs ≠ []) (all : ∀ z ∈ cs, z = c) (x : A) :
    cs.foldlM test x = test x c := by
  induction cs generalizing x with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.foldlM_cons,all z List.mem_cons_self]
    by_cases empty : zs = []
    · simp [empty]
    refine Eq.trans ?_ (ok c x)
    exact bind_congr fun y => ih empty (fun k h => all k (.tail z h)) y

variable [DecidableEq K] [DecidableEq C]

def sameChecks (xs ys : List C) : Bool :=
  decide (xs = ys) || match xs with
    | [] => false
    | c :: _ => decide (ys ≠ []) && (xs ++ ys).all (· == c)

def sameField (p q : Field K C) := decide (p.key = q.key) && sameChecks p.checks q.checks

private theorem agree (test : A → C → m A) (ok : Repeatable test)
    {xs ys : List C} (same : sameChecks xs ys) (x : A) :
    xs.foldlM test x = ys.foldlM test x ∧
    xs.reverse.foldlM test x = ys.reverse.foldlM test x := by
  simp only [sameChecks,Bool.or_eq_true,decide_eq_true_eq] at same
  rcases same with rfl|uniform
  · exact ⟨rfl,rfl⟩
  cases xs with
  | nil => contradiction
  | cons c cs =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at uniform
    obtain ⟨nonempty,all⟩ := uniform
    have one (zs : List C) (ne : zs ≠ []) (h : ∀ z ∈ zs, z = c) :
        zs.foldlM test x = test x c ∧ zs.reverse.foldlM test x = test x c :=
      ⟨collapse test ok ne h x,collapse test ok (List.reverse_ne_nil_iff.mpr ne)
        (fun z hz => h z (List.mem_reverse.mp hz)) x⟩
    have a := one (c::cs) (by simp) (fun z hz => all z (List.mem_append_left _ hz))
    have b := one ys nonempty (fun z hz => all z (List.mem_append_right _ hz))
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

/-- Input boundaries are checked newest first, then the callee runs
under its own permissions, then result checks run oldest first. -/
def call (input : I → C → m I) (output : O → C → m O) (invoke : K → I → m O)
    (p : Field K C) (x : I) : m O := do
  let arg ← p.checks.reverse.foldlM input x
  let result ← invoke p.key arg
  p.checks.foldlM output result

theorem same_call {input : I → C → m I} {output : O → C → m O}
    (entry : Repeatable input) (exit : Repeatable output) (invoke : K → I → m O)
    {p q : Field K C} (guard : sameField p q) :
    call input output invoke p = call input output invoke q := by
  simp only [sameField,Bool.and_eq_true,decide_eq_true_eq] at guard
  funext x
  unfold call
  rw [guard.1,(agree input entry guard.2 x).2]
  exact bind_congr fun _ => bind_congr fun y => (agree output exit guard.2 y).1

variable {V : Type}

/-- The other fields remain ordinary accumulator state. A callback
is observable through its invocation, including the protected effects. -/
def observe (view : Field K C → V) (step : A × V → B → m (A × Field K C))
    (a : A × V) (b : B) : m (A × V) := do
  let (payload,field) ← step a b
  pure (payload,view field)

/-- The empty arm keeps the seed. On the nonempty arm, retain its
callback only after the step has run and the field guard has succeeded.
A failed guard keeps the ordinary result of that step. -/
def guarded (view : Field K C → V) (step : A × V → B → m (A × Field K C))
    (codec : FoldChoice.Codec (A × V)) (xs : List B) (z : A) (seed : Field K C) :
    m codec.Slot := do
  let first ← match xs with
    | [] => pure (z,view seed)
    | x :: _ => do
      let (payload,next) ← step (z,view seed) x
      pure (payload,view (if sameField seed next then seed else next))
  (xs.drop 1).foldlM (fun r x => do
    pure (codec.save (← observe view step (codec.read r) x))) (codec.save first)

/-- Equality in the original monad, for all finite input lists and
all suffix steps observing the callback through its checked call. -/
theorem fold_prefix {input : I → C → m I} {output : O → C → m O}
    (entry : Repeatable input) (exit : Repeatable output) (invoke : K → I → m O)
    (step : A × (I → m O) → B → m (A × Field K C))
    (codec : FoldChoice.Codec (A × (I → m O))) (xs : List B) (z : A) (seed : Field K C) :
    let view := call input output invoke
    guarded view step codec xs z seed =
      (do pure (codec.save (← xs.foldlM (observe view step) (z,view seed)))) := by
  intro view
  have keep (next : Field K C) :
      view (if sameField seed next then seed else next) = view next := by
    split
    · exact same_call entry exit invoke (by assumption)
    rfl
  rw [← FoldChoice.fold_prefix codec _ _ _ 1]
  cases xs <;> simp [guarded,observe,keep,List.foldlM]

end Yulang.FoldCallback
