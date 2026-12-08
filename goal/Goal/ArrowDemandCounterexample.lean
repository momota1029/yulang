import Goal.FunctionOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ArrowDemandCounterexample

abbrev ArgTest := {p : Polarity} → MonoTy → Ty Empty p → Prop

private def Joint (F : ArgTest) {p : Polarity} (v : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ q, Probe.step CastTable.empty F v .int →
      Probe.step CastTable.empty F v .bool → Probe.step CastTable.empty F v q
  | .demand => True

private theorem jointStep (F : ArgTest) {p : Polarity} (v : Ty Empty p) : Joint F v := by
  apply Ty.rec (motive_1 := fun _ t => Joint F t)
    (motive_2 := fun _ _ => True) (t := v)
  all_goals try (intros; exact True.intro)
  case param => intro p impossible; exact nomatch impossible
  case int => intro p; cases p <;> simp [Joint,Probe.step,CastTable.empty]
  case bool => intro p; cases p <;> simp [Joint,Probe.step,CastTable.empty]
  case unit => intro p; cases p <;> simp [Joint,Probe.step,CastTable.empty]
  case never =>
    intro p
    cases p with
    | demand => exact True.intro
    | producer => intro q; cases q <;> simp [Probe.step]
  case any => intro p; cases p <;> simp [Joint,Probe.step]
  case nominal => intro p family; cases p <;> simp [Joint,Probe.step,CastTable.empty]
  case arrow => intro p d r dh rh; cases p <;> simp [Joint,Probe.step]
  case record => intro p rs ih; cases p <;> simp [Joint,Probe.step]
  case union =>
    intro l r iL iR q isI isB
    cases q <;> first
      | exact True.intro
      | exact ⟨iL _ isI.1 isB.1,iR _ isI.2 isB.2⟩

private def oneCast : CastTable := fun source target => source = .int ∧ target = .bool

private def Color (F : ArgTest) {p : Polarity} (v : Ty Empty p) : Prop :=
  match p with
  | .producer => Probe.step oneCast F v .int → Probe.step oneCast F v .bool
  | .demand => True

private theorem colorStep (F : ArgTest) {p : Polarity} (v : Ty Empty p) : Color F v := by
  apply Ty.rec (motive_1 := fun _ t => Color F t) (motive_2 := fun _ _ => True) (t := v)
  all_goals try (intros; exact True.intro)
  case param => intro p impossible; exact nomatch impossible
  case int => intro p; cases p <;> simp [Color,Probe.step,oneCast]
  case bool => intro p; cases p <;> simp [Color,Probe.step,oneCast]
  case unit => intro p; cases p <;> simp [Color,Probe.step,oneCast]
  case never => intro p; cases p <;> simp [Color,Probe.step]
  case any => intro p; cases p <;> simp [Color,Probe.step]
  case nominal => intro p family; cases p <;> simp [Color,Probe.step,oneCast]
  case arrow => intro p d r dh rh; cases p <;> simp [Color,Probe.step]
  case record => intro p rs ih; cases p <;> simp [Color,Probe.step]
  case union => intro l r il ir both; exact ⟨il both.1,ir both.2⟩

def strong : Demand := .inter .int .bool

theorem every_empty_argument (v : MonoTy) (takes : Accepts CastTable.empty v strong) :
    Accepts CastTable.empty v .unit := by
  intro k q _
  have both := (Order.accepts_inter_iff _ _ _ _).mp takes
  have intP := both.1 k .int (by cases k <;> exact Or.inl rfl)
  have boolP := both.2 k .bool (by cases k <;> exact Or.inl rfl)
  cases k <;> exact jointStep _ v q intP boolP

private theorem twoHeads (k : Nat) (v : MonoTy)
    (fits : ∀ (q : Probe), q.holdsAt CastTable.empty k (.int : MonoTy) → q.holdsAt oneCast k v) :
    ∀ (q : Probe), q.holdsAt CastTable.empty k strong → q.holdsAt oneCast k v := by
  have color : Probe.holdsAt oneCast k v .int → Probe.holdsAt oneCast k v .bool := by
    cases k <;> exact colorStep _ v
  have intSeen := fits .int (by cases k <;> exact Or.inl rfl)
  intro q needed
  cases q with
  | trivial => exact fits .trivial (by cases k <;> exact True.intro)
  | int => exact intSeen
  | bool => exact color intSeen
  | _ => cases k <;> simp [strong,Probe.holdsAt,Probe.step,CastTable.empty] at needed

private theorem castArrow :
    Accepts oneCast (.arrow strong .unit) (.arrow .int .any) := by
  intro k q observed
  cases k with
  | zero =>
    cases q <;> try exact observed
    case call arg answer => exact ⟨True.intro,FunctionOrder.acceptsAny oneCast .unit 0 answer observed.2⟩
  | succ d =>
    cases q <;> try exact observed
    case call arg answer => exact ⟨twoHeads d arg (fun p h => FunctionOrder.holds_from_empty oneCast d arg p (observed.1 p h)),
      FunctionOrder.acceptsAny oneCast .unit (d+1) answer observed.2⟩

/-- Quantifying over every closed argument under the empty cast table is
not enough to conclude the all-cast arrow order, even with equal results. -/
theorem empty_argument_order_not_enough :
    ¬ Subtype (.arrow .unit .unit) (.arrow strong .unit) := by
  intro claimed
  have check := claimed oneCast _ castArrow
  have call := check 1 (.call .int .trivial) ⟨fun _ h => FunctionOrder.holds_from_empty _ _ _ _ h,
    True.intro⟩
  have impossible := call.1 .unit (Or.inl rfl)
  simp [Probe.holdsAt,Probe.step,oneCast] at impossible

end Yulang.Goal.ArrowDemandCounterexample

