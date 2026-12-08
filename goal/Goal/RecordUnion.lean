import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordUnion

open CastExtension

def common (right : RecordTy Empty .producer) :
    {p : Polarity} → RecordTy Empty p → RecordTy Empty .producer
  | _,.nil => .nil
  | .producer,.cons l t rest =>
    match fieldAt right l with
    | none => common right rest
    | some other => .cons l (.union t other) (common right rest)
  | .demand,.cons _ _ _ => .nil
termination_by structural _ rows => rows

private def CommonLookup (right : RecordTy Empty .producer) {p : Polarity}
    (left : RecordTy Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ label,
      fieldAt (common right left) label = (do
        let a ← fieldAt left label
        let b ← fieldAt right label
        pure (.union a b))

theorem first_common (left right : RecordTy Empty .producer) : CommonLookup right left := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => CommonLookup right f) (t := left)
  all_goals try (intros; exact True.intro)
  case nil =>
    intro p
    cases p with
    | demand => exact True.intro
    | producer => intro label; simp [fieldAt,common]
  case cons =>
    intro p key u tail _ ih
    cases p with
    | demand => exact True.intro
    | producer =>
      intro label
      by_cases same : key=label
      · subst key
        cases rhs : fieldAt right label with
        | none =>
          rw [common,rhs,ih]
          simp [fieldAt,rhs]
        | some b =>
          simp [common,fieldAt,rhs]
      · cases rhs : fieldAt right key with
        | none => simpa [common,rhs,fieldAt,same] using ih label
        | some b => simpa [common,rhs,fieldAt,same] using ih label

/-- A producer union of records exposes exactly their common first-visible
labels. At such a label its payload is the producer union of the two
first-visible values. Neither duplicate labels nor casts change this. -/
theorem obs (left right : RecordTy Empty .producer) (casts : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt casts k (.record (common right left)) ↔
      q.holdsAt casts k (.record left) ∧ q.holdsAt casts k (.record right) := by
  cases q <;> try (cases k <;> simp [Probe.holdsAt,Probe.step]; done)
  case field key payload =>
    rw [holds_field,holds_field,holds_field,first_common left right key]
    cases l : fieldAt left key <;> cases r : fieldAt right key <;> simp
    case some.some =>
      cases k <;> cases payload <;> simp [Probe.holdsAt,Probe.step]

end Yulang.Goal.RecordUnion
