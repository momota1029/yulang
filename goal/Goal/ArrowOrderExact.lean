import Goal.FunctionOrder
import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ArrowOrderExact

/-- Domain observations must be exchanged with the *same* cast table in
the consequent. The producer tested by an arrow demand is still read with
the empty table. A Unit constant in the codomain isolates the domain. -/
def DomainOrder (source target : Demand) : Prop :=
  ∀ casts (required : MonoTy),
    Accepts casts (.arrow target .unit) (.arrow required .any) →
      Accepts casts (.arrow source .unit) (.arrow required .any)

private theorem forgetResult (casts : CastTable) (domain : Demand) (required : MonoTy)
    (actual fresh : MonoTy) (original : Demand)
    (checked : Accepts casts (.arrow domain actual) (.arrow required original)) :
    Accepts casts (.arrow domain fresh) (.arrow required .any) := by
  intro depth q seen
  cases depth with
  | zero =>
    cases q <;> try exact seen
    case call arg obs =>
      have checkedInput := (checked 0 (.call arg .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 original⟩).1
      exact ⟨checkedInput,FunctionOrder.acceptsAny casts fresh 0 obs seen.2⟩
  | succ depth =>
    cases q <;> try exact seen
    case call arg obs =>
      have checkedInput := (checked (depth+1) (.call arg .trivial) ⟨seen.1,CastExtension.triv CastTable.empty (depth+1) original⟩).1
      exact ⟨checkedInput,FunctionOrder.acceptsAny casts fresh (depth+1) obs seen.2⟩

private theorem assemble (casts : CastTable) (domain : Demand) (required : MonoTy)
    (actual : MonoTy) (out : Demand)
    (inputCheck : Accepts casts (.arrow domain .unit) (.arrow required .any))
    (outputCheck : Accepts casts actual out) :
    Accepts casts (.arrow domain actual) (.arrow required out) := by
  intro depth q seen
  cases depth with
  | zero =>
    cases q <;> try exact seen
    case call arg obs =>
      exact ⟨(inputCheck 0 (.call arg .trivial) ⟨True.intro,True.intro⟩).1,outputCheck 0 obs seen.2⟩
  | succ depth =>
    cases q <;> try exact seen
    case call arg obs =>
      exact ⟨(inputCheck (depth+1) (.call arg .trivial) ⟨seen.1,True.intro⟩).1,
        outputCheck (depth+1) obs seen.2⟩

private theorem arrowCheck {small large : Demand} {left right : MonoTy}
    (domains : DomainOrder small large) (outputs : Subtype left right)
    (casts : CastTable) (need : Demand)
    (haveTarget : Accepts casts (.arrow large right) need) :
    Accepts casts (.arrow small left) need := by
  cases need with
  | param i => exact nomatch i
  | any => exact FunctionOrder.acceptsAny _ _
  | never => exact False.elim (haveTarget 0 .int True.intro)
  | int => exact False.elim (haveTarget 0 .int (Or.inl rfl))
  | bool => exact False.elim (haveTarget 0 .bool (Or.inl rfl))
  | unit => exact False.elim (haveTarget 0 .unit (Or.inl rfl))
  | nominal f => exact False.elim (haveTarget 0 (.nominal f) (Or.inl rfl))
  | record fields => exact False.elim (haveTarget 0 .records True.intro)
  | inter a b =>
    obtain ⟨leftFit,rightFit⟩ := (Order.accepts_inter_iff _ _ _ _).mp haveTarget
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨arrowCheck domains outputs casts a leftFit,arrowCheck domains outputs casts b rightFit⟩
  | arrow input out =>
    have inLarge := forgetResult casts large input right .unit out haveTarget
    have inSmall := domains casts input inLarge
    have outLarge := FunctionOrder.arrow_output casts large right input out haveTarget
    exact assemble casts small input left out inSmall (outputs casts out outLarge)
termination_by sizeOf need

/-- Exact split for the frozen arrow subtyping relation. This is a reduction,
not a finite decision procedure for the all-cast domain condition. -/
theorem subtype_iff (a b : Demand) (u v : MonoTy) :
    Subtype (.arrow a u) (.arrow b v) ↔ DomainOrder a b ∧ Subtype u v := by
  constructor
  · intro compare
    refine ⟨?_,FunctionOrder.sub_arrow_result compare⟩
    intro c d withUnit
    have withV := forgetResult c b d .unit v .any withUnit
    have withU := compare c (.arrow d .any) withV
    exact forgetResult c a d u .unit .any withU
  · rintro ⟨domains,results⟩ casts need haveTarget
    exact arrowCheck domains results casts need haveTarget

/-- For a domain that has an exact producer representation in the empty
table, one actual closed argument is an exact contravariance test. The
hypothesis is stronger than a one-way polarity approximation. -/
theorem rigid_domain_iff (input targetInput : Demand) (output targetOutput repr : MonoTy)
    (same : ∀ (k : Nat) (obs : Probe),
      obs.holdsAt CastTable.empty k targetInput ↔ obs.holdsAt CastTable.empty k repr) :
    Subtype (.arrow input output) (.arrow targetInput targetOutput) ↔
      Accepts CastTable.empty repr input ∧ Subtype output targetOutput := by
  refine ⟨?_,?_⟩
  · intro h
    exact ⟨FunctionOrder.sub_arrow_accepts_argument h (fun k q sees => (same k q).mp sees),
      FunctionOrder.sub_arrow_result h⟩
  · rintro ⟨arg,out⟩
    have dom := FunctionOrder.arrow_domain output (fun k q seen => (same k q).mpr (arg k q seen))
    exact Order.subtype_trans dom (FunctionOrder.arrow_result out targetInput)

end Yulang.Goal.ArrowOrderExact

