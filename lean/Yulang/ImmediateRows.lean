import Yulang.CallEmission

/-!
# An argument that never touches its effect sink

The input rows need not be empty. Pending work, emissions and earlier
row indices are observable even if this argument itself is a value.
The value state includes lexical reads, source sites and all diagnostics.
-/
namespace Yulang.ImmediateRows

open CallEmission

structure Effects where
  rows : List (List Nat)
  emissions : List Nat
  dots : Nat
  calls : Nat
  infixCalls : Nat

def enter (e : Effects) : Effects :=
  { e with rows := e.rows ++ [[]] }

/-- Graph::argument observes only emissions since entry and pops a
fresh empty sink only if no later row has been issued. -/
def finish (before after : Effects) : Effects × Option Nat :=
  let i := before.rows.length
  let pending := before.dots != after.dots || before.calls != after.calls ||
    before.infixCalls != after.infixCalls
  let incoming := after.rows[i]?.getD []
  let sent := after.emissions.drop before.emissions.length
  if pending || !incoming.isEmpty || sent.contains i then
    (after, some i)
  else if i + 1 = after.rows.length then
    ({ after with rows := after.rows.dropLast }, none)
  else
    (after, none)

theorem fresh_empty (e : Effects) : finish e (enter e) = (e, none) := by
  simp [finish, enter]

universe u v

/-- The expression still runs once, including its value allocations.
Its result may itself carry effects at a different, already existing row. -/
theorem immediate {S : Type u} {V : Type v} (read : S → V × S) (s : S) (e : Effects)
    (collect : S → Effects → (V × S) × Effects)
    (independent : ∀ state rows, collect state rows = (read state, rows)) :
    (let (output, after) := collect s (enter e)
     (output, finish e after)) = (read s, e, none) := by
  simp [independent, fresh_empty]

theorem observation (e : Effects) :
    checkArgument e.rows.length ((enter e).rows[e.rows.length]?.getD [])
      ((enter e).emissions.drop e.emissions.length) false none = true := by
  simp [enter, checkArgument]

/-- Inside an ordinary or a computation parameter, existentially adding
an isolated argument row has no effect on the old solution. -/
theorem extend_iff {K : Type u} (sub : Nat → Nat → Prop) (rows : Nat → K → Prop)
    (a : BoundaryShape.Arrow) (value : Nat) (action : Option Nat) (now fresh : Nat)
    (latent : a.2.2 < fresh) (current : now < fresh) :
    Applies sub rows a value none action now ↔
      ∃ more : Nat → K → Prop, (∀ i, i < fresh → more i = rows i) ∧
        Applies sub more a value (some fresh) action now := by
  constructor
  · intro h
    let more := fun i => if i = fresh then (fun _ : K => False) else rows i
    have old (i : Nat) (lt : i < fresh) : more i = rows i :=
      ite_eq_right (Nat.ne_of_lt lt)
    refine ⟨more, old, h.1, ?_, ?_⟩
    · simpa only [Includes, old _ latent, old _ current] using h.2.1
    · intro i eq
      cases Option.some.inj eq
      simp [Includes, more]
  · rintro ⟨more, old, h⟩
    refine ⟨h.1, ?_, by simp⟩
    simpa only [Includes, old _ latent, old _ current] using h.2.1

end Yulang.ImmediateRows
