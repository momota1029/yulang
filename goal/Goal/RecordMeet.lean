import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordMeet

open CastExtension

def combineFields (right : RecordTy Empty .demand) :
    {p : Polarity} → RecordTy Empty p → RecordTy Empty .demand
  | _,.nil => right
  | .demand,.cons label value tail =>
    let field := match fieldAt right label with
      | none => value
      | some other => .inter value other
    .cons label field (combineFields right tail)
  | .producer,.cons _ _ _ => right
termination_by structural _ rows => rows

private def FirstLookup (right : RecordTy Empty .demand) {p : Polarity}
    (left : RecordTy Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => ∀ label,
    fieldAt (combineFields right left) label =
      (match fieldAt left label, fieldAt right label with
      | some u,some v => some (.inter u v)
      | some u,none => some u
      | none,rest => rest)

theorem first_combined (left right : RecordTy Empty .demand) : FirstLookup right left := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => FirstLookup right fs) (t := left)
  all_goals try (intros; exact True.intro)
  case nil =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand => intro label; rfl
  case cons =>
    intro p key value tail _ ih
    cases p with
    | producer => exact True.intro
    | demand =>
      intro label
      by_cases same : key = label
      · subst key
        cases found : fieldAt right label <;> simp [combineFields,fieldAt,found]
      · simpa [combineFields,fieldAt,same] using ih label

/-- Record demand intersections expose the union of first-visible labels.
A common label keeps the union of its two demand observations via inter.
This is the opposite label operation from a producer union of records. -/
theorem obs (left right : RecordTy Empty .demand) (casts : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt casts k (.record (combineFields right left)) ↔
      q.holdsAt casts k (.inter (.record left) (.record right)) := by
  rw [Order.demand_inter_probes]
  cases q <;> try (cases k <;> simp [Probe.holdsAt,Probe.step]; done)
  case field label payload =>
    rw [holds_field,holds_field,holds_field,first_combined left right label]
    cases fieldAt left label <;> cases fieldAt right label <;> simp
    exact Order.demand_inter_probes _ _ _ _ _

def fuse (a b : Demand) : Demand :=
  match a,b with
  | .record l,.record r => .record (combineFields r l)
  | .any,u => u
  | u,.any => u
  | .int,.int => .int
  | .bool,.bool => .bool
  | .unit,.unit => .unit
  | _,_ => .inter a b

private theorem any_obs_implied (c : CastTable) (k : Nat) (q : Probe) (t : Demand) :
    q.holdsAt c k (.any : Demand) → q.holdsAt c k t := by
  cases q <;> cases k <;> simp [Probe.holdsAt,Probe.step]
  all_goals exact CastExtension.triv _ _ _

theorem fuse_obs (a b : Demand) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (fuse a b) ↔ q.holdsAt c k a ∨ q.holdsAt c k b := by
  cases a <;> cases b
  all_goals first
  | contradiction
  | exact (obs _ _ _ _ _).trans (Order.demand_inter_probes _ _ _ _ _)
  | exact Order.demand_inter_probes _ _ _ _ _
  | solve | simp only [fuse,or_self]
  | exact ⟨Or.inl,fun h => h.elim id (any_obs_implied c k q _)⟩
  | exact ⟨Or.inr,fun h => h.elim (any_obs_implied c k q _) id⟩

mutual
  def prepare : {p : Polarity} → Ty Empty p → Ty Empty p
    | .demand,.inter a b => fuse (prepare a) (prepare b)
    | .demand,.record fs => .record (prepareFields fs)
    | _,t => t
  termination_by structural _ t => t

  def prepareFields : {p : Polarity} → RecordTy Empty p → RecordTy Empty p
    | .demand,.cons l t rest => .cons l (prepare t) (prepareFields rest)
    | _,fs => fs
  termination_by structural _ fs => fs
end

private def Obs {p : Polarity} (t : Ty Empty p) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (prepare t) ↔ q.holdsAt c k t

private def RowObs {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (.record (prepareFields fs)) ↔ q.holdsAt c k (.record fs)

theorem prepare_obs {p : Polarity} (t : Ty Empty p) : Obs t := by
  apply Ty.rec (motive_1 := fun _ t => Obs t) (motive_2 := fun _ fs => RowObs fs) (t := t)
  case param => intro p i; exact nomatch i
  case int | bool | unit | any | never | nominal | arrow | nil =>
    intro p
    cases p <;> intros <;> first | (unfold Obs; intros; rfl) | (unfold RowObs; intros; rfl)
  case union => intros; unfold Obs; intros; rfl
  case inter =>
    intro a b left right c k q
    change q.holdsAt c k (fuse (prepare a) (prepare b)) ↔ _
    rw [fuse_obs,left,right,Order.demand_inter_probes]
  case record =>
    intro p fs ih
    cases p with
    | producer => intro c k q; rfl
    | demand => exact ih
  case cons =>
    intro p label value tail seen later c k q
    cases p with
    | producer => rfl
    | demand =>
      change q.holdsAt c k (.record (.cons label (prepare value) (prepareFields tail))) ↔ _
      cases q <;> try (cases k <;> rfl)
      case field expected sub =>
        by_cases same : label=expected
        · subst expected
          simpa [holds_field,fieldAt] using seen c k sub
        · simpa [holds_field,fieldAt,same] using later c k (.field expected sub)

end Yulang.Goal.RecordMeet
