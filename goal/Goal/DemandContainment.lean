import Goal.RecordDecision

set_option warningAsError true
set_option autoImplicit false

-- Keep the existing instance names; this module provides the shared
-- executable equality used by the two comparisons.
namespace Yulang.Goal.SubtypeWitness
deriving instance DecidableEq for Ty, RecordTy
end Yulang.Goal.SubtypeWitness

namespace Yulang.Goal.DemandContainment

open CastExtension

/-- Pointwise inclusion of observations, stronger than relying on one
favorable cast table. Arrow domains are still interpreted at the empty
table, exactly as in the frozen observation judgment. -/
def Includes {p : Polarity} (weak strong : Ty Empty p) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe),
    q.holdsAt c k weak → q.holdsAt c k strong

private theorem any_included {p : Polarity} (strong : Ty Empty p) :
    Includes (.any : Ty Empty p) strong := by
  intro c k q held
  cases k <;> cases q <;> first | exact triv _ _ _ | contradiction

theorem union_probe (c : CastTable) (k : Nat) (q : Probe) (a b : MonoTy) :
    q.holdsAt c k (.union a b) ↔ q.holdsAt c k a ∧ q.holdsAt c k b := by
  cases k <;> cases q <;> simp [Probe.holdsAt,Probe.step]

theorem arrows {p : Polarity} {di dj : Ty Empty p.flip} {oi oj : Ty Empty p}
    (input : Includes dj di) (output : Includes oi oj) :
    Includes (.arrow di oi) (.arrow dj oj) := by
  intro c k q held
  cases k with
  | zero =>
    cases q <;> try exact held
    case call arg probe => exact ⟨held.1,output c 0 probe held.2⟩
  | succ k =>
    cases q <;> try exact held
    case call arg probe =>
      exact ⟨fun t h => held.1 t (input CastTable.empty k t h),output c (k+1) probe held.2⟩

/-- At a closed demand arrow, the producer domain is itself a legal
observation argument. This gives a converse to structural containment,
with the domain premise at the empty table, not at an arbitrary table. -/
theorem demand_arrow_iff (left right : MonoTy) (a b : Demand) :
    Includes (Ty.arrow (p := .demand) left a) (.arrow right b) ↔
    (∀ k q, Probe.holdsAt CastTable.empty k right q →
      Probe.holdsAt CastTable.empty k left q) ∧ Includes a b := by
  constructor
  · intro h
    constructor
    · intro k q seen
      have hit := h CastTable.empty (k+1) (.call left .trivial)
        ⟨fun _ obs => obs,triv CastTable.empty (k+1) a⟩
      exact hit.1 q seen
    · intro c k q seen
      cases k with
      | zero => exact (h c 0 (.call .never q) ⟨True.intro,seen⟩).2
      | succ k =>
        exact (h c (k+1) (.call .never q)
          ⟨fun t _ => FunctionOrder.neverProbe c k t,seen⟩).2
  · rintro ⟨input,output⟩ c k q seen
    cases k with
    | zero =>
      cases q <;> try exact seen
      case call arg test => exact ⟨seen.1,output c 0 test seen.2⟩
    | succ k =>
      cases q <;> try exact seen
      case call arg test =>
        exact ⟨fun t need => seen.1 t (input k t need),output c (k+1) test seen.2⟩

private def compareRows {p : Polarity}
    (rec : Ty Empty p → Ty Empty p → Bool) (weak strong : RecordTy Empty p) : Bool :=
  (RecordDecision.labels weak).all fun label =>
    match fieldAt weak label with
    | none => true
    | some x => match fieldAt strong label with
      | none => false
      | some y => rec x y

private theorem rows_included {p : Polarity} {rec : Ty Empty p → Ty Empty p → Bool}
    (sound : ∀ x y, rec x y = true → Includes x y)
    (weak strong : RecordTy Empty p) (ok : compareRows rec weak strong = true) :
    Includes (.record weak) (.record strong) := by
  intro c k q held
  cases q
  case field label payload =>
    obtain ⟨x,visible,obs⟩ := (holds_field c k weak label payload).mp held
    have tested := List.all_eq_true.mp ok label (RecordDecision.labels_complete weak label x visible)
    rw [visible] at tested
    cases dst : fieldAt strong label with
    | none => simp [dst] at tested
    | some y =>
      exact (holds_field c k strong label payload).mpr
        ⟨y,dst,sound x y (by simpa [dst] using tested) c k payload obs⟩
  all_goals cases k <;> exact held

/-- Sufficient compositional check. The fuel is an implementation
budget, not a small-model theorem. Returning false is inconclusive. -/
def checkAt : Nat → {p : Polarity} → Ty Empty p → Ty Empty p → Bool
  | 0,_,w,s => decide (w=s)
  | fuel+1,_,w,s =>
    if w=s then true else
    match w,s with
    | .any,_ => true
    | _,.never => true
    | .inter l r,s => checkAt fuel l s && checkAt fuel r s
    | w,.union l r => checkAt fuel w l && checkAt fuel w r
    | w,.inter l r => checkAt fuel w l || checkAt fuel w r
    | .union l r,s => checkAt fuel l s || checkAt fuel r s
    | .record l,.record r => compareRows (checkAt fuel) l r
    | .arrow di oi,.arrow dj oj => checkAt fuel dj di && checkAt fuel oi oj
    | _,_ => false

theorem soundAt (fuel : Nat) {p : Polarity} (weak strong : Ty Empty p)
    (ok : checkAt fuel weak strong = true) : Includes weak strong := by
  induction fuel generalizing p with
  | zero =>
    have eq : weak=strong := of_decide_eq_true ok
    subst strong
    exact fun _ _ _ obs => obs
  | succ fuel ih =>
    by_cases eq : weak=strong
    · subst strong
      exact fun _ _ _ obs => obs
    · unfold checkAt at ok
      simp only [eq,ite_false] at ok
      split at ok
      · exact any_included _
      · exact fun c k q _ => FunctionOrder.neverProbe c k q
      · have both := Bool.and_eq_true_iff.mp ok
        intro c k q obs
        rcases (Order.demand_inter_probes c _ _ k q).mp obs with left | right
        · exact ih _ _ both.1 c k q left
        · exact ih _ _ both.2 c k q right
      · have both := Bool.and_eq_true_iff.mp ok
        intro c k q obs
        exact (union_probe c k q _ _).mpr ⟨ih _ _ both.1 c k q obs,ih _ _ both.2 c k q obs⟩
      · intro c k q obs
        apply (Order.demand_inter_probes c _ _ k q).mpr
        exact (Bool.or_eq_true_iff.mp ok).elim
          (fun good => .inl (ih _ _ good c k q obs))
          (fun good => .inr (ih _ _ good c k q obs))
      · intro c k q obs
        have parts := (union_probe c k q _ _).mp obs
        exact (Bool.or_eq_true_iff.mp ok).elim
          (fun good => ih _ _ good c k q parts.1)
          (fun good => ih _ _ good c k q parts.2)
      · exact rows_included (fun a b h => ih a b h) _ _ ok
      · have both := Bool.and_eq_true_iff.mp ok
        exact arrows (ih _ _ both.1) (ih _ _ both.2)
      · contradiction

def check {p : Polarity} (weak strong : Ty Empty p) : Bool :=
  checkAt (GroundCheck.nodeCount weak + GroundCheck.nodeCount strong) weak strong

theorem sound {p : Polarity} {weak strong : Ty Empty p} (ok : check weak strong = true) :
    Includes weak strong := soundAt _ weak strong ok

/-- Flatten record meets before comparing a demand only after the raw
comparison has not found a proof. Observations, including all hidden
duplicate labels after the first one, retain the frozen semantics. -/
def preparedCheck (weak strong : Demand) : Bool :=
  check weak strong || check (RecordMeet.prepare weak) (RecordMeet.prepare strong)

theorem prepared_sound {weak strong : Demand}
    (proof : preparedCheck weak strong = true) : Includes weak strong := by
  rcases Bool.or_eq_true_iff.mp proof with raw | normalized
  · exact sound raw
  · intro c k q seen
    exact (RecordMeet.prepare_obs strong c k q).mp
      (sound normalized c k q ((RecordMeet.prepare_obs weak c k q).mpr seen))

end Yulang.Goal.DemandContainment
