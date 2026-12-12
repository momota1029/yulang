import Fresh.EffectCaseReturn

/-! An operation selector is either a Boolean literal or a binding
    of the entire payload. Only an unguarded binding subtracts a key.
    All operation bodies receive the original continuation summary. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

structure Operation (n : Nat) where
  key : Key
  literal : Option Bool
  body : Code n
  guard : Option (Code n) := none

namespace Operation
variable (a : Operation n)

def arm : Arm n :=
  ⟨match a.literal with | none => .bind | some b => .bit b,a.body,a.guard⟩

def total := a.literal.isNone && a.guard.isNone

theorem not_total {x} (miss : a.arm.Miss x) : a.total = false := by
  cases a with
  | mk _ lit _ guard =>
    cases lit <;> cases guard <;> simp_all [Arm.Miss,arm,Pat.pick,total]

end Operation

abbrev Ops (n : Nat) := List (Operation n)

namespace Ops

def removes (ops : Ops n) (z : Zone n) (o : Mark n) :=
  ops.any fun a => decide (o = origin z a.key) && a.total

def residual (ops : Ops n) (z : Zone n) (row : Events n) :=
  row.filter fun o => !(removes ops z o)

theorem removed (ops : Ops n) (z o) :
    removes ops z o = true ↔
      ∃ a ∈ ops, o = origin z a.key ∧ a.literal = none ∧ a.guard = none := by
  simp [removes,Operation.total]

theorem retained (ops : Ops n) (z row o) :
    o ∈ residual ops z row ↔ o ∈ row ∧ removes ops z o = false := by
  simp [residual]

theorem partial_kept {ops : Ops n} {z row o} (mem : o ∈ (row : Events n))
    (incomplete : ∀ a ∈ ops, o = origin z a.key → a.total = false) :
    o ∈ residual ops z row := by
  refine (retained ..).mpr ⟨mem,?_⟩
  rw [removes,List.any_eq_false]
  intro a m
  by_cases hit : o = origin z a.key <;> simp [hit,incomplete a m]

def infer (Γ : Ctx n) (allow : Permission) : Ops n → Option (Summary n)
  | [] => some .empty
  | a :: as =>
    if allow.allows a.key then
      (a.arm.infer Γ booleans).bind fun b => (infer Γ allow as).map b.merge
    else none

inductive Typing (Γ : Ctx n) (allow : Permission) : Ops n → Summary n → Prop where
  | nil : Typing Γ allow [] .empty
  | cons {a : Operation n} {as b r}
      (permitted : allow.allows a.key = true) (head : a.arm.Typing Γ booleans b)
      (tail : Typing Γ allow as r) : Typing Γ allow (a :: as) (b.merge r)

theorem exact (Γ : Ctx n) (allow as s) : infer Γ allow as = some s ↔ Typing Γ allow as s := by
  constructor
  · induction as generalizing s with
    | nil => intro eq; cases eq; exact .nil
    | cons a as ih =>
      rw [infer]
      split
      · intro h
        obtain ⟨b,m,ok⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨r,ty,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .cons (by assumption) ((a.arm.exact ..).mp m) (ih _ ty)
      · intro h; contradiction
  · intro ty
    induction ty with
    | nil => rfl
    | cons perm head _ ih => simp [infer,perm,(Arm.exact ..).mpr head,ih]

theorem Typing.allowed {Γ allow as s} (ty : Typing (n := n) Γ allow as s) :
    ∀ a ∈ as, allow.allows a.key = true := by
  induction ty with
  | nil => simp
  | cons perm _ _ ih => exact List.forall_mem_cons.mpr ⟨perm,ih⟩

end Ops
end Fresh.Effect.Branch
