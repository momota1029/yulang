import Yulang.GeneralDeclarativeI65I74G21IndependentProjection535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeI65 (State Request)

structure TaggedNativeSlot536 where
  ordinal : Nat
  parameter : Parameter
  lowerArg : Argument Nat
  upperArg : Argument Nat

/-- This view is of the typed native endpoints; it does not allocate or
identify any raw graph vertex. The row/value tags remain in the arguments. -/
def readTaggedSlot536 (key : Nat) (lower upper : Endpoint Nat) (s : Site) :
    Option TaggedNativeSlot536 := do
  let l ← atPosition key s.ordinal lower
  let r ← atPosition key s.ordinal upper
  if physicalKind l = s.parameter.kind ∧ physicalKind r = s.parameter.kind then
    some ⟨s.ordinal,s.parameter,l,r⟩
  else none

def ExactTaggedSlot536 (key : Nat) (lower upper : Endpoint Nat) (s : Site)
    (x : TaggedNativeSlot536) : Prop :=
  x.ordinal = s.ordinal ∧ x.parameter = s.parameter ∧
    atPosition key s.ordinal lower = some x.lowerArg ∧
    atPosition key s.ordinal upper = some x.upperArg ∧
    physicalKind x.lowerArg = s.parameter.kind ∧ physicalKind x.upperArg = s.parameter.kind

theorem tagged_slot_read_is_exact_on_both_native_sides536 {key lower upper s out} :
    readTaggedSlot536 key lower upper s = some out ↔ ExactTaggedSlot536 key lower upper s out := by
  constructor
  · intro h
    obtain ⟨l,lr,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,rr,remain⟩ := Option.bind_eq_some_iff.mp rest
    split at remain
    · rename_i kind
      cases Option.some.inj remain
      exact ⟨rfl,rfl,lr,rr,kind.1,kind.2⟩
    · cases remain
  · rcases out with ⟨ord,param,l,r⟩
    rintro ⟨ordEq,paramEq,lRead,rRead,lKind,rKind⟩
    change ord = s.ordinal at ordEq
    change param = s.parameter at paramEq
    subst ord param
    simp [readTaggedSlot536,lRead,rRead,lKind,rKind]

private theorem every_tagged_slot_can_be_materialized536 {A B : Type}
    {f : A → Option B} (xs : List A) (has : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨slot,head⟩ := has a (List.mem_cons_self ..)
    obtain ⟨later,tail⟩ := ih (fun x hx => has x (List.mem_cons_of_mem _ hx))
    exact ⟨slot::later,by simp [List.mapM_cons,head,tail]⟩

private theorem paired_slots_have_the_same_ordinal536 {key : Nat} {lower upper : Endpoint Nat} {tape : List Site} {out : List TaggedNativeSlot536}
    (ran : tape.mapM (readTaggedSlot536 key lower upper) = some out) :
    out.map TaggedNativeSlot536.ordinal = tape.map Site.ordinal ∧
      ∀ i : Nat, ∀ x, out[i]? = some x → ∃ s, tape[i]? = some s ∧ ExactTaggedSlot536 key lower upper s x := by
  induction tape generalizing out with
  | nil =>
    cases Option.some.inj ran
    simp
  | cons s ss ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨slot,atSlot,later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail,atTail,all⟩ := Option.bind_eq_some_iff.mp later
    cases Option.some.inj all
    have ep := tagged_slot_read_is_exact_on_both_native_sides536.mp atSlot
    have tr := ih atTail
    refine ⟨by simp [ep.1,tr.1],?_⟩
    intro j x hx
    cases j with
    | zero =>
      cases Option.some.inj hx
      exact ⟨s,rfl,ep⟩
    | succ j => exact tr.2 j x hx

theorem successful_projector_supplies_every_original_tagged_endpoint_argument536
    {s : State} {q : Request} {w tape code}
    (good : projectOriginalMixedHead s q w tape = some code) :
    ∃ (a : OriginalProjectedAssembly s q w tape code) (out : List TaggedNativeSlot536),
      tape.mapM (readTaggedSlot536 a.key a.input.left.endpoint a.input.right.endpoint) = some out ∧
      out.map TaggedNativeSlot536.ordinal = List.range a.args.length ∧
      ∀ i : Nat, ∀ x, out[i]? = some x →
        ∃ site, tape[i]? = some site ∧
          ExactTaggedSlot536 a.key a.input.left.endpoint a.input.right.endpoint site x := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly good
  obtain ⟨_,_,_,order,accepts⟩ := check_tape_exact.mp a.kindCheck
  obtain ⟨out,read⟩ := every_tagged_slot_can_be_materialized536 tape (fun site mem => by
    obtain ⟨_,_,_,l,r,ll,rr,lk,rk⟩ := site_check_exact.mp (accepts site mem)
    exact ⟨⟨site.ordinal,site.parameter,l,r⟩,
      tagged_slot_read_is_exact_on_both_native_sides536.mpr ⟨rfl,rfl,ll,rr,lk,rk⟩⟩)
  obtain ⟨slots,authority⟩ := paired_slots_have_the_same_ordinal536 read
  exact ⟨a,out,read,slots.trans order,authority⟩

end Yulang.G21OriginalKind535
