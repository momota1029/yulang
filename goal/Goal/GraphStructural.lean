import Goal.ProducerBranchBounds
import Goal.GraphDemandStructure
import Goal.GraphArrowDomain
import Goal.SharedFields
import Goal.ExactRecord
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphStructural

open SharedRecordCertificate

/-- A syntactic false clause used only where a written record lacks a
first-visible required label. Its impossibility holds at the empty cast
table, so it cannot be made valid by a different assignment. -/
def missing {α : Type} : Bound α := .subtype .any (.record .nil)

private theorem never_missing {α : Type} (a : (p : Polarity) → α → Ty Empty p) :
    ¬ Apply.Holds a (missing : Bound α) := by
  change ¬ Subtype .any (.record .nil)
  exact fun h => (ExactRecord.subtype_to_record_iff _ _).mp h

def fieldClause {α : Type} (source target : RecordTy α .producer) (l : Nat) : Bound α :=
  match readField target l with
  | none => .subtype .never .any
  | some wanted =>
    match readField source l with
    | none => missing
    | some actual => .subtype actual wanted

def recordClauses {α : Type} (source target : RecordTy α .producer) : List (Bound α) :=
  (fieldLabels target).map (fieldClause source target)

theorem record_exact {α : Type} (source target : RecordTy α .producer)
    (a : (p : Polarity) → α → Ty Empty p) :
    Apply.Holds a (.subtype (.record source) (.record target)) ↔
      ∀ b ∈ recordClauses source target, Apply.Holds a b := by
  change Subtype (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [ExactRecord.subtype_iff]
  constructor
  · intro respects b use
    obtain ⟨label,_,rfl⟩ := List.mem_map.mp use
    cases targetRead : readField target label with
    | none =>
      rw [fieldClause,targetRead]
      exact Order.never_is_bottom _
    | some wanted =>
      have observed : CastExtension.fieldAt (target.subst a) label = some (wanted.subst a) := by
        simp only [read_walks_with_subst,targetRead,Option.map_some]
      obtain ⟨give,loc,below⟩ := respects label _ observed
      cases sourceRead : readField source label with
      | none => simp only [read_walks_with_subst,sourceRead,Option.map_none] at loc; contradiction
      | some actual =>
        simp only [read_walks_with_subst,sourceRead,Option.map_some,Option.some.injEq] at loc
        rw [fieldClause,targetRead,sourceRead]
        simpa only [Apply.Holds,loc] using below
  · intro holds label wanted seen
    cases targetRead : readField target label with
    | none => simp only [read_walks_with_subst,targetRead,Option.map_none] at seen; contradiction
    | some targetValue =>
      simp only [read_walks_with_subst,targetRead,Option.map_some,Option.some.injEq] at seen
      subst wanted
      have mem : fieldClause source target label ∈ recordClauses source target :=
        List.mem_map.mpr ⟨label,read_label target label targetValue targetRead,rfl⟩
      have clause := holds (fieldClause source target label) mem
      cases sourceRead : readField source label with
      | none =>
        rw [fieldClause,targetRead,sourceRead] at clause
        exact False.elim (never_missing a clause)
      | some actual =>
        rw [fieldClause,targetRead,sourceRead] at clause
        exact ⟨actual.subst a,by simp [read_walks_with_subst,sourceRead],clause⟩

private theorem any_domain (target : Demand) (k : Nat) (q : Probe)
    (h : q.holdsAt CastTable.empty k (.any : Demand)) :
    q.holdsAt CastTable.empty k target := by
  cases k <;> cases q <;>
    first | contradiction | exact CastExtension.triv _ _ _

def looseDomain {n : Nat} (l r : Ty (Fin n) .demand) : Bool :=
  decide (l = r) || decide (l = .any)

private theorem loose_domain_sound {n : Nat} (l r : Ty (Fin n) .demand)
    (loose : looseDomain l r = true) (a : Lexical.Assignment n) :
    ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k (l.subst a) → q.holdsAt CastTable.empty k (r.subst a) := by
  rcases Bool.or_eq_true_iff.mp loose with equal | top
  · have h := of_decide_eq_true equal
    subst r
    exact fun _ _ h => h
  · have h := of_decide_eq_true top
    subst l
    exact any_domain _

theorem arrow_exact {n : Nat} (l r : Ty (Fin n) .demand)
    (p q : Ty (Fin n) .producer) (a : Lexical.Assignment n)
    (loose : looseDomain l r = true) :
    Apply.Holds a (.subtype (.arrow l p) (.arrow r q)) ↔ Apply.Holds a (.subtype p q) := by
  change Subtype (.arrow (l.subst a) (p.subst a)) (.arrow (r.subst a) (q.subst a)) ↔
    Subtype (p.subst a) (q.subst a)
  exact ⟨FunctionOrder.sub_arrow_result,fun h => Order.subtype_trans
    (FunctionOrder.arrow_domain _ (loose_domain_sound l r loose a))
    (FunctionOrder.arrow_result h _)⟩

def step {n : Nat} : Bound (Fin n) → Option (List (Bound (Fin n)))
  | .subtype (.record source) (.record target) => some (recordClauses source target)
  | .subtype (.arrow l p) (.arrow r q) =>
    if looseDomain l r then some [.subtype p q]
    else (GraphArrowDomain.requirements l r).map (List.cons (.subtype p q))
  | edge@(.subtype (.union _ _) _) | edge@(.accepts (.union _ _) _) =>
    some (ProducerBranchBounds.divide edge)
  | b => GraphDemandStructure.step b

theorem step_exact {n : Nat} (b : Bound (Fin n)) (rows : List (Bound (Fin n)))
    (expanded : step b = some rows) (a : Lexical.Assignment n) :
    Apply.Holds a b ↔ ∀ c ∈ rows, Apply.Holds a c := by
  unfold step at expanded
  split at expanded
  · cases expanded
    exact record_exact _ _ a
  · rename_i l p r q
    split at expanded
    · rename_i loose
      cases expanded
      simpa using arrow_exact _ _ _ _ a loose
    · cases which : GraphArrowDomain.requirements l r with
      | none => simp [which] at expanded
      | some clauses =>
        have exact : .subtype p q::clauses = rows := by simpa [which] using expanded
        subst rows
        exact GraphArrowDomain.split_exact a l r p q clauses which
  · cases expanded
    exact ProducerBranchBounds.equivalent_bound _ _
  · cases expanded
    exact ProducerBranchBounds.equivalent_bound _ _
  · exact GraphDemandStructure.step_exact _ _ expanded a

/-- Recursion is structurally bounded by the size of the written bound.
Stopping early is exact too: the undecoded row is retained, not accepted. -/
def peel {n : Nat} : Nat → Bound (Fin n) → List (Bound (Fin n))
  | 0,b => [b]
  | fuel+1,b =>
    match step b with
    | none => [b]
    | some rows => rows.flatMap (peel fuel)

theorem peel_exact {n : Nat} (a : Lexical.Assignment n) (fuel : Nat)
    (b : Bound (Fin n)) :
    Apply.Holds a b ↔ ∀ c ∈ peel fuel b, Apply.Holds a c := by
  induction fuel generalizing b with
  | zero => simp [peel]
  | succ fuel ih =>
    cases reduced : step b with
    | none => simp [peel,reduced]
    | some rows =>
      simp only [peel,reduced]
      rw [step_exact b rows reduced a]
      constructor
      · intro all c used
        obtain ⟨parent,found,child⟩ := List.mem_flatMap.mp used
        exact (ih parent).mp (all parent found) c child
      · intro all parent found
        exact (ih parent).mpr (fun c child => all c (List.mem_flatMap.mpr ⟨parent,found,child⟩))

private def width {n : Nat} : Bound (Fin n) → Nat
  | .subtype p q => GroundCheck.nodeCount p + GroundCheck.nodeCount q + 1
  | .accepts p q => GroundCheck.nodeCount p + GroundCheck.nodeCount q + 1

/-- Closed intersections can already be checked as one written
acceptance, on either a closed producer or a single slot. Preserve the
packed form instead of expanding it and repeating the same producer. -/
def keepPacked {n : Nat} : Bound (Fin n) → Bool
  | .accepts p d@(.inter _ _) =>
    (CloseWrittenType.close d).isSome &&
      ((CloseWrittenType.close p).isSome || (CloseWrittenType.paramName p).isSome)
  | _ => false

def expand {n : Nat} (b : Bound (Fin n)) : List (Bound (Fin n)) :=
  if keepPacked b then [b] else peel (width b) b

theorem expand_exact {n : Nat} (a : Lexical.Assignment n) (b : Bound (Fin n)) :
    Apply.Holds a b ↔ ∀ c ∈ expand b, Apply.Holds a c := by
  unfold expand
  split
  · simp
  · exact peel_exact a _ b

def view (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.flatMap expand,s.body⟩

theorem same_instances (s : Scheme) (t : MonoTy) : (view s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,good,constraints,body⟩
    refine ⟨a,good,?_,body⟩
    intro b seen
    have check : Apply.Holds a b := (expand_exact a b).mpr (fun c child => by
      have inside : c ∈ (view s).bounds := List.mem_flatMap.mpr ⟨b,seen,child⟩
      cases c <;> exact constraints _ inside)
    cases b <;> exact check
  · rintro ⟨a,good,constraints,body⟩
    refine ⟨a,good,?_,body⟩
    intro c seen
    obtain ⟨b,found,child⟩ := List.mem_flatMap.mp seen
    have before : Apply.Holds a b := by cases b <;> exact constraints _ found
    have check := (expand_exact a b).mp before c child
    cases c <;> exact check

#print axioms arrow_exact
#print axioms record_exact
#print axioms same_instances

end Yulang.Goal.GraphStructural
