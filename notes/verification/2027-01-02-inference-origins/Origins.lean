import Std

/-!
A query may include a name, binding, projection, or other discriminator.
Success exposes both the identity of the origin and the observed value.
A program is a well-founded decision tree. Its next query can depend on
every previous answer, including absence. The whole observation interface
is assumed to be read-only and deterministic.
-/
namespace Yuami.Origins

abbrev Answer (I V : Type) := Option (I × V)
abbrev Env (K I V : Type) := K → Answer I V
abbrev Trace (K I V : Type) := List (K × Answer I V)

inductive Program (K I V A : Type) where
  | done (result : A)
  | ask (key : K) (next : Answer I V → Program K I V A)

variable {K I V A : Type}

def run (env : Env K I V) : Program K I V A → Trace K I V × A
  | .done a => ([], a)
  | .ask k next =>
    let tail := run env (next (env k))
    ((k, env k) :: tail.1, tail.2)

def Agrees (old now : Env K I V) (log : Trace K I V) :=
  ∀ e, e ∈ log → now e.1 = old e.1

/-- Only the keys encountered on the original path are required.
The conclusion preserves the order and multiplicity of reads. -/
theorem replay (old now : Env K I V) (p : Program K I V A)
    (same : Agrees old now (run old p).1) : run now p = run old p := by
  induction p with
  | done a => rfl
  | ask k next ih =>
    rw [run] at same
    have eq : now k = old k := same (k, old k) (.head _)
    have rest : Agrees old now (run old (next (old k))).1 :=
      fun e h => same e (.tail _ h)
    rw [run, run, eq, ih (old k) rest]

/-- The recorded answers themselves suffice when the old environment
is unavailable. The trace must come from the original run. -/
theorem validate (old now : Env K I V) (p : Program K I V A)
    (checked : ∀ e, e ∈ (run old p).1 → now e.1 = e.2) :
    run now p = run old p := by
  have recorded (q : Program K I V A) : ∀ e, e ∈ (run old q).1 → old e.1 = e.2 := by
    induction q with
    | done a => intro e h; cases h
    | ask k next ih =>
      intro e h
      rw [run] at h
      cases h with
      | head => rfl
      | tail _ t => exact ih (old k) e t
  exact replay old now p (fun e h => (checked e h).trans (recorded p e h).symm)

/-- A changed region may include keys added by a different suffix.
The region must cover every change to a lookup, including shadowing. -/
theorem unaffected (old now : Env K I V) (p : Program K I V A)
    (changed : K → Prop) (outside : ∀ k, ¬ changed k → now k = old k)
    (apart : ∀ e, e ∈ (run old p).1 → ¬ changed e.1) :
    run now p = run old p :=
  replay old now p (fun e h => outside e.1 (apart e h))

private def before : Env Bool Nat Nat
  | true => some (1, 7)
  | false => none

private def after : Env Bool Nat Nat
  | true => some (1, 7)
  | false => some (2, 8)

private def probe : Program Bool Nat Nat Bool :=
  .ask true fun
    | none => .done false
    | some _ => .ask false fun v => .done v.isSome

/-- The first successful read still agrees. The previously absent second
binding is now present and changes the result. -/
theorem positiveOnly :
    (run before probe).1 = [(true, some (1, 7)), (false, none)] ∧
    (∀ k v, (k, some v) ∈ (run before probe).1 → after k = before k) ∧
    (run before probe).2 ≠ (run after probe).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k v h
    change (k, some v) ∈ [(true, some (1, 7)), (false, none)] at h
    cases h with
    | head => rfl
    | tail _ t =>
      cases t with
      | tail _ empty => cases empty
  · intro h
    change false = true at h
    cases h

private def shared : Env Bool Nat Nat := fun _ => some (1, 7)

private def separate : Env Bool Nat Nat
  | true => some (1, 7)
  | false => some (2, 7)

private def aliases : Program Bool Nat Nat Bool :=
  .ask true fun
    | none => .done false
    | some (i, _) => .ask false fun
      | none => .done false
      | some (j, _) => .done (i == j)

/-- The two names still yield the same values. Only the second origin
changes, so the names cease to alias each other. -/
theorem valuesOnly :
    (∀ k, (shared k).map Prod.snd = (separate k).map Prod.snd) ∧
    (run shared aliases).2 ≠ (run separate aliases).2 := by
  constructor
  · intro k
    cases k <;> rfl
  · intro h
    change true = false at h
    cases h

#print axioms replay
#print axioms validate
#print axioms unaffected
#print axioms positiveOnly
#print axioms valuesOnly
end Yuami.Origins
