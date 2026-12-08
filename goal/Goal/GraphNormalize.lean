import Goal.FiniteGraphPacket
import Goal.GraphStructural
import Goal.GraphClosedCall
import Goal.GraphDomainClosure
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphNormalize

open CloseWrittenType

/-- Evaluate just the closed part of a constraint. Unsupported closed
subtyping remains undecided, not false. Bottom is valid even when the
target refers to a slot. -/
def static {n : Nat} : Bound (Fin n) → Option Bool
  | .subtype .never _ | .accepts .never _ => some true
  | .subtype source target => do
    let p ← close source
    let q ← close target
    RecordDecision.check p q
  | .accepts source demand => do
    let p ← close source
    let d ← close demand
    some (GroundCheck.accepts p d)

theorem static_exact {n : Nat} (b : Bound (Fin n)) (v : Bool)
    (decided : static b = some v) (a : Lexical.Assignment n) :
    v = true ↔ Apply.Holds a b := by
  cases b with
  | subtype p q =>
    by_cases bottom : p = .never
    · subst p
      have equal : v = true := (Option.some.inj decided).symm
      exact ⟨fun _ => Order.never_is_bottom _,fun _ => equal⟩
    · have reduction : static (.subtype p q) =
          (do let p' ← close p; let q' ← close q; RecordDecision.check p' q') := by
        cases p <;> simp_all [static]
      rw [reduction] at decided
      cases ep : close p with
      | none => simp [ep] at decided
      | some u =>
        cases eq : close q with
        | none => simp [ep,eq] at decided
        | some w =>
          have hit : RecordDecision.check u w = some v := by simpa [ep,eq] using decided
          have shape : RecordDecision.supported w = true := by
            by_cases inside : RecordDecision.rawSupported (ArrowUnion.prepare w) = true
            · exact inside
            · simp [RecordDecision.check,inside] at hit
          have exactCheck := RecordDecision.check_exact u w shape
          simpa only [hit,Option.some.injEq,Apply.Holds,
            closed_subst p u ep a,closed_subst q w eq a] using exactCheck
  | accepts p d =>
    by_cases bottom : p = .never
    · subst p
      have equal : v = true := (Option.some.inj decided).symm
      exact ⟨fun _ k obs _ => FunctionOrder.neverProbe _ k obs,fun _ => equal⟩
    · have reduction : static (.accepts p d) =
          (do let p' ← close p; let d' ← close d; some (GroundCheck.accepts p' d')) := by
        cases p <;> simp_all [static]
      rw [reduction] at decided
      cases ep : close p with
      | none => simp [ep] at decided
      | some u =>
        cases ed : close d with
        | none => simp [ep,ed] at decided
        | some w =>
          have hit : GroundCheck.accepts u w = v := by simpa [ep,ed] using decided
          simpa only [hit,Apply.Holds,closed_subst p u ep a,closed_subst d w ed a]
            using GroundCheck.accepts_iff u w

/-- Read the remaining clauses. `none` means a statically impossible
closed conjunct, not that a dynamic shape was unrecognized. -/
def retain {n : Nat} : List (Bound (Fin n)) → Option (List (Bound (Fin n)))
  | [] => some []
  | b::tail =>
    match static b with
    | some false => none
    | some true => retain tail
    | none => (retain tail).map (List.cons b)

def allHolds {n : Nat} (a : Lexical.Assignment n) (bounds : List (Bound (Fin n))) : Prop :=
  ∀ b ∈ bounds, Apply.Holds a b

private theorem consHolds {n : Nat} (a : Lexical.Assignment n)
    (b : Bound (Fin n)) (tail : List (Bound (Fin n))) :
    allHolds a (b::tail) ↔ Apply.Holds a b ∧ allHolds a tail := by
  unfold allHolds
  constructor
  · intro h
    exact ⟨h _ List.mem_cons_self,fun _ hmem => h _ (List.mem_cons_of_mem _ hmem)⟩
  · rintro ⟨head,rest⟩ x used
    exact (List.mem_cons.mp used).elim (fun same => same ▸ head) (rest x)

theorem retain_exact {n : Nat} (a : Lexical.Assignment n) (bounds : List (Bound (Fin n))) :
    (match retain bounds with
      | none => False
      | some checked => allHolds a checked) ↔ allHolds a bounds := by
  induction bounds with
  | nil => exact Iff.rfl
  | cons b tail ih =>
    rw [consHolds]
    cases h : static b with
    | none =>
      cases rest : retain tail with
      | none =>
        simp only [rest] at ih
        simp only [retain,h,rest,Option.map_none]
        exact ⟨False.elim,fun t => ih.mpr t.2⟩
      | some reduced =>
        simp only [rest] at ih
        simp only [retain,h,rest,Option.map_some]
        exact (consHolds _ _ _).trans (and_congr Iff.rfl ih)
    | some verdict =>
      cases verdict
      · simp only [retain,h]
        exact ⟨False.elim,fun t => Bool.noConfusion ((static_exact _ _ h a).mpr t.1)⟩
      · simp only [retain,h]
        exact ⟨fun seen => ⟨(static_exact _ _ h a).mp rfl,ih.mp seen⟩,fun t => ih.mpr t.2⟩

def view (s : Scheme) : Option Scheme :=
  (retain (s.bounds.flatMap GraphStructural.expand)).map
    (fun residual => ⟨s.parameters,residual,s.body⟩)

private theorem instance_written {s : Scheme} {t : MonoTy} :
    s.Instance t ↔ ∃ a : Lexical.Assignment s.parameters,
      Intro.Compatible a ∧ allHolds a s.bounds ∧ s.body.subst a = t := by
  constructor
  · rintro ⟨a,good,all,seen⟩
    refine ⟨a,good,?_,seen⟩
    intro b mem
    cases b <;> exact all _ mem
  · rintro ⟨a,good,all,seen⟩
    refine ⟨a,good,?_,seen⟩
    intro b mem
    cases b <;> exact all _ mem

private def remainingHolds {n : Nat} (a : Lexical.Assignment n) :
    Option (List (Bound (Fin n))) → Prop
  | none => False
  | some rest => allHolds a rest

private theorem transformed_exact {n : Nat} (a : Lexical.Assignment n)
    {bounds : List (Bound (Fin n))} {out : Option (List (Bound (Fin n)))}
    (h : retain bounds = out) : remainingHolds a out ↔ allHolds a bounds := by
  rw [← h]
  exact retain_exact a bounds

theorem view_exact (s : Scheme) (t : MonoTy) :
    (match view s with
      | none => False
      | some normalized => normalized.Instance t) ↔ s.Instance t := by
  rw [← GraphStructural.same_instances s t]
  cases h : retain (s.bounds.flatMap GraphStructural.expand) with
  | none =>
    simp only [view,h,Option.map_none]
    refine ⟨False.elim,?_⟩
    intro saved
    obtain ⟨a,_,seen,_⟩ := instance_written.mp saved
    exact (transformed_exact (n := s.parameters) a h).mpr seen
  | some bounds =>
    simp only [view,h,Option.map_some]
    rw [instance_written,instance_written]
    constructor
    · rintro ⟨a,compatible,holds,body⟩
      exact ⟨a,compatible,(transformed_exact (n := s.parameters) a h).mp holds,body⟩
    · rintro ⟨a,compatible,holds,body⟩
      exact ⟨a,compatible,(transformed_exact (n := s.parameters) a h).mpr holds,body⟩

private def someModel : Option Scheme → Prop
  | none => False
  | some s => ∃ t, s.Instance t

private theorem structural_model (s : Scheme) : someModel (view s) ↔ ∃ t, s.Instance t := by
  cases seen : view s with
  | none =>
    simp only [someModel]
    refine ⟨False.elim,?_⟩
    rintro ⟨t,fits⟩
    have valid := (view_exact s t).mpr fits
    simp only [seen] at valid
  | some r =>
    simp only [someModel]
    constructor
    · rintro ⟨t,fit⟩
      exact ⟨t,(view_exact s t).mp (by simpa only [seen] using fit)⟩
    · rintro ⟨t,fit⟩
      exact ⟨t,by simpa only [seen] using (view_exact s t).mpr fit⟩

/-- Alternate exact structural decomposition and symbolic call relay.
Only an eligible written step triggers another pass. Exhausting fuel or
space leaves residual constraints, never a negative verdict. -/
def saturate : Nat → Scheme → Option Scheme
  | 0,s => some (GraphFreeDemand.prune s)
  | fuel+1,s =>
    if s.bounds.length ≤ 128 && GraphClosedCall.applicable s then
      match view (GraphClosedCall.prepare s) with
      | none => none
      | some next => saturate fuel next
    else some (GraphFreeDemand.prune s)

theorem saturate_exact (fuel : Nat) (s : Scheme) :
    someModel (saturate fuel s) ↔ ∃ t, s.Instance t := by
  induction fuel generalizing s with
  | zero => exact GraphFreeDemand.prune_equisatisfiable s
  | succ fuel ih =>
    by_cases usable : (s.bounds.length ≤ 128 && GraphClosedCall.applicable s) = true
    · have back := (structural_model (GraphClosedCall.prepare s)).trans
        (GraphClosedCall.prepare_equisatisfiable s)
      cases reached : view (GraphClosedCall.prepare s) with
      | none => simpa [saturate,usable,reached] using back
      | some next =>
        have pass : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
          simpa [reached,someModel] using back
        simpa [saturate,usable,reached] using (ih next).trans pass
    · simpa [saturate,usable,someModel] using GraphFreeDemand.prune_equisatisfiable s

def settle (fuel : Nat) (s : Scheme) : Option Scheme :=
  if s.bounds.length ≤ 128 && GraphDomainClosure.active s then
    match view (GraphDomainClosure.prepare s) with
    | none => none
    | some next => saturate fuel next
  else saturate fuel s

theorem settle_exact (fuel : Nat) (s : Scheme) :
    someModel (settle fuel s) ↔ ∃ t, s.Instance t := by
  by_cases early : (s.bounds.length ≤ 128 && GraphDomainClosure.active s) = true
  · have eligible := (Bool.and_eq_true_iff.mp early).2
    have back := (structural_model (GraphDomainClosure.prepare s)).trans
      (GraphDomainClosure.prepare_equisatisfiable s eligible)
    cases seen : view (GraphDomainClosure.prepare s) with
    | none => simpa [settle,early,seen] using back
    | some next =>
      have part : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
        simpa [seen,someModel] using back
      simpa [settle,early,seen] using (saturate_exact fuel next).trans part
  · simpa [settle,early] using saturate_exact fuel s

def working (s : Scheme) : Option Scheme :=
  match view s with
  | none => none
  | some r => settle (min 16 (s.parameters+1)) r

theorem working_exact (s : Scheme) : someModel (working s) ↔ ∃ t, s.Instance t := by
  refine Iff.trans ?_ (structural_model s)
  cases seen : view s with
  | none => simp [working,seen]
  | some residual =>
    simpa [working,seen,someModel] using settle_exact (min 16 (s.parameters+1)) residual

def eligible (s : Scheme) : Bool := s.parameters ≤ 64 && s.bounds.length ≤ 128

def supported (s : Scheme) : Bool :=
  eligible s && match working s with
  | none => true
  | some residual => residual.bounds.length ≤ 128 && FiniteGraphPacket.supported residual

/-- A second exact finite-graph decision after observation-preserving
conjunct splitting and evaluation of static constraints. Exceeding either
cap or encountering an unsupported residual returns `none`. -/
def decision (s : Scheme) : Option Bool :=
  if eligible s then
    match working s with
    | none => some false
    | some residual =>
      if residual.bounds.length ≤ 128 then FiniteGraphPacket.check residual else none
  else none

theorem supported_is_decided (s : Scheme) : (decision s).isSome = supported s := by
  unfold decision supported
  by_cases room : eligible s = true
  · simp only [room,Bool.true_and,ite_true]
    cases h : working s with
    | none => rfl
    | some residual =>
      by_cases fit : residual.bounds.length ≤ 128
      · simp [fit,FiniteGraphPacket.supported_is_decision]
      · simp [fit]
  · have h : eligible s = false := Bool.eq_false_iff.mpr room
    simp [h]

theorem yes_has_model (s : Scheme) (hit : decision s = some true) : ∃ t, s.Instance t := by
  by_cases room : eligible s = true
  · cases shaped : working s with
    | none => simp [decision,room,shaped] at hit
    | some residual =>
      by_cases fit : residual.bounds.length ≤ 128
      · have ran : FiniteGraphPacket.check residual = some true := by
          simpa [decision,room,shaped,fit] using hit
        apply (working_exact s).mp
        simpa only [shaped,someModel] using FiniteGraphPacket.positive_model residual ran
      · simp [decision,room,shaped,fit] at hit
  · simp [decision,room] at hit

theorem no_has_no_model (s : Scheme) (hit : decision s = some false) : ¬ ∃ t, s.Instance t := by
  intro member
  have valid := (working_exact s).mpr member
  by_cases room : eligible s = true
  · cases shaped : working s with
    | none => simp only [shaped,someModel] at valid
    | some residual =>
      by_cases fit : residual.bounds.length ≤ 128
      · have ran : FiniteGraphPacket.check residual = some false := by
          simpa [decision,room,shaped,fit] using hit
        exact FiniteGraphPacket.negative_impossibility residual ran
          (by simpa only [shaped,someModel] using valid)
      · simp [decision,room,shaped,fit] at hit
  · simp [decision,room] at hit

theorem positive_complete (s : Scheme) (ready : supported s = true)
    (real : ∃ t, s.Instance t) : decision s = some true := by
  cases h : decision s with
  | none => simpa [h,ready] using supported_is_decided s
  | some answer =>
    cases answer
    · exact False.elim (no_has_no_model s h real)
    · rfl

#print axioms static_exact
#print axioms view_exact
#print axioms saturate_exact
#print axioms settle_exact
#print axioms working_exact
#print axioms yes_has_model
#print axioms no_has_no_model

end Yulang.Goal.GraphNormalize
