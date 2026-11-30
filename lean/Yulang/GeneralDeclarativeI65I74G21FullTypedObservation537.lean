import Yulang.GeneralDeclarativeI65I74G21OriginalInlineRigid536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (State Request)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRecursiveNominalIntervals (Endpoint)

structure ObservedOperand537 where
  typed : TaggedNativeSlot536
  query : Expr
  carrier : Expr

structure FullNativeObservation537 where
  frontier : NativeFrontier536
  args : List ObservedOperand537

def readObservedOperand537 (frontier : NativeFrontier536) (lower upper : Endpoint Nat)
    (slot : Site) : Option ObservedOperand537 := do
  let typed ← readTaggedSlot536 frontier.key lower upper slot
  let query ← frontier.projected[slot.ordinal]?
  let carrier ← frontier.actual[slot.ordinal]?
  pure ⟨typed,query,carrier⟩

def ExactObservedOperand537 (frontier : NativeFrontier536) (lower upper : Endpoint Nat)
    (slot : Site) (row : ObservedOperand537) : Prop :=
  ExactTaggedSlot536 frontier.key lower upper slot row.typed ∧
    frontier.projected[slot.ordinal]? = some row.query ∧
    frontier.actual[slot.ordinal]? = some row.carrier

theorem observed_operand_replay_iff_both_typed_endpoints_and_both_original_children537
    {frontier lower upper slot row} :
    readObservedOperand537 frontier lower upper slot = some row ↔
      ExactObservedOperand537 frontier lower upper slot row := by
  constructor
  · intro h
    obtain ⟨typed,first,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨query,qRead,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨carrier,cRead,out⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj out
    exact ⟨tagged_slot_read_is_exact_on_both_native_sides536.mp first,qRead,cRead⟩
  · rcases row with ⟨tag,query,carrier⟩
    rintro ⟨tagged,qs,cs⟩
    have t := tagged_slot_read_is_exact_on_both_native_sides536.mpr tagged
    simp [readObservedOperand537,t,qs,cs]

/-- All slots are retained in the typed description. A slot is not
removed merely because the query will not visit it. -/
def readFullNativeObservation537 (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) {n : Nat} (pos : Positions n) (root : Fin n) :
    Option FullNativeObservation537 := do
  let source ← readOriginalKindInput s q w
  let f ← readFlatNativeFrontier536 s q w tape pos root
  let args ← tape.mapM (readObservedOperand537 f source.left.endpoint source.right.endpoint)
  pure ⟨f,args⟩

def ExactFullNativeObservation537 (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) {n : Nat} (pos : Positions n) (root : Fin n)
    (out : FullNativeObservation537) : Prop :=
  ∃ source : OriginalKindInput s q w,
    readOriginalKindInput s q w = some source ∧
    ExactFlatNativeFrontier536 s q w tape pos root out.frontier ∧
    All₂ (ExactObservedOperand537 out.frontier source.left.endpoint source.right.endpoint) tape out.args

theorem pairedByMapM537 {A B : Type} {f : A → Option B} {R : A → B → Prop}
    (equiv : ∀ a b, f a = some b ↔ R a b) {xs : List A} {ys : List B} :
    xs.mapM f = some ys ↔ All₂ R xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      intro h
      cases Option.some.inj h
      exact .nil
    | cons x xs ih =>
      intro h
      rw [List.mapM_cons] at h
      obtain ⟨y,head,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,part,same⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj same
      exact .cons ((equiv ..).mp head) (ih part)
  · intro h
    induction h with
    | nil => rfl
    | cons head tail ih =>
      simp [List.mapM_cons,(equiv ..).mpr head,ih]

theorem full_native_observation_is_exact_without_dropping_any_original_slot537
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} {out} :
    readFullNativeObservation537 s q w tape pos root = some out ↔
      ExactFullNativeObservation537 s q w tape pos root out := by
  constructor
  · intro h
    obtain ⟨source,first,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨frontier,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨all,reads,outEq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj outEq
    exact ⟨source,first,flat_native_frontier_exactly_pairs_the_original_lower_carrier_and_query536.mp found,
      (pairedByMapM537 (fun _ _ => observed_operand_replay_iff_both_typed_endpoints_and_both_original_children537)).mp reads⟩
  · rcases out with ⟨f,args⟩
    rintro ⟨source,atSource,frontier,all⟩
    have read := flat_native_frontier_exactly_pairs_the_original_lower_carrier_and_query536.mpr frontier
    have rows := (pairedByMapM537
      (fun _ _ => observed_operand_replay_iff_both_typed_endpoints_and_both_original_children537)).mpr all
    simp [readFullNativeObservation537,atSource,read,rows]

private theorem exact_slot_ordinals537 {f l r ts rs}
    (all : All₂ (ExactObservedOperand537 f l r) ts rs) :
    rs.map (fun row => row.typed.ordinal) = ts.map Site.ordinal := by
  induction all with
  | nil => rfl
  | cons head tail ih => simp [head.1.1,ih]

theorem every_read_observation_keeps_the_complete_authored_arity_and_order537
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} {out}
    (ran : readFullNativeObservation537 s q w tape pos root = some out) :
    out.args.map (fun a => a.typed.ordinal) = List.range out.frontier.projected.length ∧
    out.args.length = out.frontier.actual.length := by
  obtain ⟨_,_,f,rows⟩ := full_native_observation_is_exact_without_dropping_any_original_slot537.mp ran
  obtain ⟨_,key,children,ops,_,_,pre,pairs,form⟩ := f.2.1
  have width {A B : Type} {p : A → B → Prop} {xs : List A} {ys : List B}
      (h : All₂ p xs ys) : ys.length = xs.length := by
    induction h with
    | nil => rfl
    | cons a rest ih => exact congrArg Nat.succ ih
  have equalOps : ops = out.frontier.projected := (Expr.nominal.inj form).2.symm
  have eq : out.frontier.projected.length = children.length :=
    (congrArg List.length equalOps).symm.trans
       ((width pairs).trans (checked_tape_has_exact_length pre))
  have idx := (exact_slot_ordinals537 rows).trans (check_tape_exact.mp pre).2.2.2.1
  refine ⟨by simpa only [eq] using idx,?_⟩
  exact (width rows).trans ((width pairs).symm.trans
    ((congrArg List.length equalOps).trans f.2.2.2.symm))

end Yulang.G21OriginalKind535
