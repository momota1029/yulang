import Goal.AnnotationViews
import Goal.BoundlessLet
import Goal.ArrowOrderExact
import Goal.GroundCheck
import Goal.ExactRecord
import Goal.AtomUnionOrder
import Goal.DisjointDomain
import Goal.ArrowUnion
import Goal.RecordMeet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordDecision

open GroundCheck CastExtension

def rigid (d : Demand) : Option MonoTy :=
  (BoundlessLet.read d).map (AnnotationTy.toTy .producer)

theorem rigid_represents (d : Demand) (p : MonoTy) (selected : rigid d = some p) :
    ∀ (k : Nat) (obs : Probe),
      obs.holdsAt CastTable.empty k d ↔ obs.holdsAt CastTable.empty k p := by
  unfold rigid at selected
  cases read : BoundlessLet.read d with
  | none => simp [read] at selected
  | some tag =>
    simp [read] at selected
    subst p
    intro k q
    rw [← BoundlessLet.reads_exact d tag read]
    exact AnnotationViews.holds_eq CastTable.empty k tag q

inductive DomainPlan where
  | represented (argument : MonoTy)
  | atomic (requirements : AtomDomain.Tree)
  | impossible

def domainPlan (d : Demand) : Option DomainPlan :=
  match rigid (RecordMeet.prepare d) with
  | some t => some (.represented t)
  | none =>
    if DisjointDomain.disjoint d then some .impossible
    else (AtomDomain.read d).map .atomic

def DomainPlan.check (plan : DomainPlan) (actual : Demand) : Bool :=
  match plan with
  | .represented t => GroundCheck.accepts t actual
  | .atomic tree => AtomDomain.within tree.heads actual
  | .impossible => true

theorem chosen_domain_exact (input target : Demand) (output desired : MonoTy)
    (plan : DomainPlan) (chosen : domainPlan target = some plan) :
    Subtype (.arrow input output) (.arrow target desired) ↔
      plan.check input = true ∧ Subtype output desired := by
  unfold domainPlan at chosen
  cases r : rigid (RecordMeet.prepare target) with
  | some arg =>
    simp [r] at chosen
    subst plan
    exact (ArrowOrderExact.rigid_domain_iff input target output desired arg
      (fun k q => (RecordMeet.prepare_obs target CastTable.empty k q).symm.trans
        (rigid_represents (RecordMeet.prepare target) arg r k q))).trans (and_congr (GroundCheck.accepts_iff _ _).symm Iff.rfl)
  | none =>
    by_cases disjoint : DisjointDomain.disjoint target = true
    · simp [r,disjoint] at chosen
      subst plan
      exact (ArrowOrderExact.subtype_iff input target output desired).trans
        (and_congr ⟨fun _ => rfl,fun _ => DisjointDomain.exact input target disjoint⟩ Iff.rfl)
    · cases dec : AtomDomain.read target with
      | none => simp [r,dec,disjoint] at chosen
      | some tree =>
        simp [r,dec,disjoint] at chosen
        subst plan
        rw [AtomDomain.read_type target tree dec]
        exact (ArrowOrderExact.subtype_iff input tree.demand output desired).trans
          (and_congr (AtomDomain.exact input tree) Iff.rfl)

/- A closed fragment of the all-cast *target* type: top, rigid heads,
bottom, records with rawSupported payloads, and arrows with represented or atomic-conjunction demands and
supported results. The source can be any pure closed producer. -/
mutual
  def rawSupported : {p : Polarity} → Ty Empty p → Bool
    | _,.record fields => rowsSupported fields
    | .producer,.arrow d tail => (domainPlan d).isSome && rawSupported tail
    | .producer,.union left right => (AtomUnionOrder.read (.union left right)).isSome
    | _,.any | _,.never | _,.int | _,.bool | _,.unit | _,.nominal _ => true
    | _,_ => false
  termination_by structural _ t => t

  def rowsSupported : {p : Polarity} → RecordTy Empty p → Bool
    | _,.nil => true
    | _,.cons _ field tail => rawSupported field && rowsSupported tail
  termination_by structural _ f => f
end

def labels : {p : Polarity} → RecordTy Empty p → List Nat
  | _,.nil => []
  | _,.cons label _ tail => label::labels tail
termination_by structural _ row => row

theorem labels_complete {p : Polarity} (rows : RecordTy Empty p) :
    ∀ label t, fieldAt rows label = some t → label ∈ labels rows := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => ∀ label t, fieldAt f label = some t → label ∈ labels f) (t := rows)
  all_goals try (intros; exact True.intro)
  case nil => intro p label t seen; simp [fieldAt] at seen
  case cons =>
    intro p key before tail _ ih label t seen
    by_cases h : key=label
    · subst key
      exact List.mem_cons_self
    · have there : fieldAt tail label = some t := by simpa [fieldAt,h] using seen
      exact List.mem_cons_of_mem _ (ih label t there)

theorem field_supported {p : Polarity} (rows : RecordTy Empty p) :
    ∀ label t, fieldAt rows label = some t → rowsSupported rows = true → rawSupported t = true := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => ∀ label t, fieldAt f label = some t → rowsSupported f = true →
      rawSupported t = true) (t := rows)
  all_goals try (intros; exact True.intro)
  case nil => intro p label t found; simp [fieldAt] at found
  case cons =>
    intro p key before tail _ ih label t found within
    have pair : rawSupported before = true ∧ rowsSupported tail = true := by
      simpa [rowsSupported] using within
    by_cases h : key=label
    · have eq : before=t := by simpa [fieldAt,h] using found
      subst t
      exact pair.1
    · exact ih label t (by simpa [fieldAt,h] using found) pair.2

def compareFields (recurse : MonoTy → MonoTy → Bool)
    (source target : RecordTy Empty .producer) : Bool :=
  (labels target).all fun l =>
    match fieldAt target l with
    | none => true
    | some t =>
      match fieldAt source l with
      | none => false
      | some u => recurse u t

theorem fields_exact (recurse : MonoTy → MonoTy → Bool)
    (source target : RecordTy Empty .producer)
    (atField : ∀ l u v, fieldAt source l = some u → fieldAt target l = some v →
      (recurse u v = true ↔ Subtype u v)) :
    compareFields recurse source target = true ↔ RecordOrder.Pairs source target := by
  constructor
  · intro yes l v showV
    have result := List.all_eq_true.mp yes l (labels_complete target l v showV)
    cases showU : fieldAt source l with
    | none => simp [showV,showU] at result
    | some u =>
      have ok : recurse u v = true := by simpa [showV,showU] using result
      exact ⟨u,rfl,(atField l u v showU showV).mp ok⟩
  · intro pairs
    apply List.all_eq_true.mpr
    intro l _
    cases showV : fieldAt target l with
    | none => simp
    | some v =>
      obtain ⟨u,showU,below⟩ := pairs l v showV
      simpa [showV,showU] using (atField l u v showU showV).mpr below

def decideAt : Nat → MonoTy → MonoTy → Bool
  | 0,_,_ => false
  | fuel+1,p,t =>
    match t with
    | .any => true
    | .never => GroundCheck.accepts p .int && GroundCheck.accepts p .bool
    | .int => GroundCheck.accepts p .int
    | .bool => GroundCheck.accepts p .bool
    | .unit => GroundCheck.accepts p .unit
    | .nominal f => GroundCheck.accepts p (.nominal f)
    | .union left right =>
      match AtomUnionOrder.read (.union left right) with
      | none => false
      | some tree => AtomUnionOrder.check p tree.heads
    | .arrow input out =>
      match domainPlan input with
      | none => false
      | some plan =>
        match p with
        | .never => true
        | .union l r => decideAt fuel l t && decideAt fuel r t
        | .arrow d r => plan.check d && decideAt fuel r out
        | _ => false
    | .record fields =>
      match p with
      | .never => true
      | .union l r => decideAt fuel l t && decideAt fuel r t
      | .record found => compareFields (decideAt fuel) found fields
      | _ => false
    | _ => false

theorem exactAt (fuel : Nat) (source target : MonoTy)
    (fits : rawSupported target = true)
    (size : nodeCount source + nodeCount target < fuel) :
    decideAt fuel source target = true ↔ Subtype source target := by
  induction fuel generalizing source target with
  | zero => omega
  | succ fuel ih =>
    cases target with
    | any =>
      refine ⟨?_,fun _ => rfl⟩
      intro _ casts demand known k p needed
      have pass := known k p needed
      cases k <;> cases p <;> simp_all [Probe.holdsAt,Probe.step]
      all_goals exact CastExtension.triv _ _ _
    | never =>
      simp only [decideAt,Bool.and_eq_true,GroundCheck.accepts_iff,AtomOrderExact.bottom_iff]
    | int =>
      exact (GroundCheck.accepts_iff _ _).trans (AtomOrderExact.subtype_iff source .int).symm
    | bool =>
      exact (GroundCheck.accepts_iff _ _).trans (AtomOrderExact.subtype_iff source .bool).symm
    | unit =>
      exact (GroundCheck.accepts_iff _ _).trans (AtomOrderExact.subtype_iff source .unit).symm
    | nominal f =>
      exact (GroundCheck.accepts_iff _ _).trans (AtomOrderExact.subtype_iff source (.nominal f)).symm
    | union left right =>
      cases decoded : AtomUnionOrder.read (.union left right) with
      | none => simp [rawSupported,decoded] at fits
      | some tree =>
        have known := AtomUnionOrder.read_exact (.union left right) tree decoded
        change (match AtomUnionOrder.read (.union left right) with
          | none => false
          | some tree => AtomUnionOrder.check source tree.heads) = true ↔ Subtype source (.union left right)
        rw [decoded,known]
        exact AtomUnionOrder.check_exact source tree
    | arrow input output =>
      cases choice : domainPlan input with
      | none => simp [rawSupported,choice] at fits
      | some plan =>
        have outputOK : rawSupported output = true := by
          simpa [rawSupported,choice] using fits
        cases source with
        | param x => exact nomatch x
        | never => exact ⟨fun _ => Order.never_is_bottom _,fun _ => by simp [decideAt,choice]⟩
        | union l r =>
          have total : 1+nodeCount l+nodeCount r+nodeCount (.arrow input output) < fuel+1 := size
          have h₁ := ih l (.arrow input output) fits (by omega)
          have h₂ := ih r (.arrow input output) fits (by omega)
          simp only [decideAt,choice,Bool.and_eq_true,h₁,h₂,Order.union_is_join]
        | arrow d r =>
          have total : (1+nodeCount d+nodeCount r)+(1+nodeCount input+nodeCount output)<fuel+1 := size
          have h := ih r output outputOK (by omega)
          have expose := chosen_domain_exact d input r output plan choice
          simp only [decideAt,choice,Bool.and_eq_true,h,expose]
        | _ =>
          simp only [decideAt,choice]
          refine ⟨fun no => by contradiction,?_⟩
          intro subtype
          have test := FunctionOrder.arrow_accepts_intro CastTable.empty input output .never .any
            (Order.never_accepts_all_demands _ _) (FunctionOrder.acceptsAny _ _)
          have saw := subtype CastTable.empty _ test 0 (.call .never .trivial) ⟨True.intro,True.intro⟩
          exact False.elim saw
    | record desired =>
      cases source with
      | param x => exact nomatch x
      | never => exact ⟨fun _ => Order.never_is_bottom _,fun _ => rfl⟩
      | union l r =>
        have total : 1+nodeCount l+nodeCount r+nodeCount (.record desired) < fuel+1 := size
        have h₁ := ih l (.record desired) fits (by omega)
        have h₂ := ih r (.record desired) fits (by omega)
        have combined := Order.union_is_join l r (.record desired)
        change (decideAt fuel l (.record desired) && decideAt fuel r (.record desired)) = true ↔ _
        rw [Bool.and_eq_true, h₁,h₂,combined]
      | record found =>
        change compareFields (decideAt fuel) found desired = true ↔ _
        apply Iff.trans (fields_exact (decideAt fuel) found desired ?_) (ExactRecord.subtype_iff _ _).symm
        intro label u v foundU foundV
        have a := GroundCheck.fieldNodeCount found label u foundU
        have b := GroundCheck.fieldNodeCount desired label v foundV
        have total : (1+fieldCount found)+(1+fieldCount desired)<fuel+1 := size
        exact ih u v (field_supported desired label v foundV fits) (by omega)
      | _ =>
        change false=true ↔ _
        rw [ExactRecord.subtype_to_record_iff]
        simp [ExactRecord.ToRecord]
    | _ => simp [rawSupported] at fits

/-- Function joins are tested in an observation-equivalent form. The
returned scheme always retains its original, authored producer type. -/
def supported (target : MonoTy) : Bool :=
  rawSupported (ArrowUnion.prepare target)

def check (source target : MonoTy) : Option Bool :=
  let prepared := ArrowUnion.prepare target
  if rawSupported prepared then some (decideAt (nodeCount source + nodeCount prepared + 1) source prepared)
  else none

theorem check_exact (source target : MonoTy) (within : supported target = true) :
    check source target = some true ↔ Subtype source target := by
  have inside : rawSupported (ArrowUnion.prepare target) = true := within
  simp only [check,inside,ite_true,Option.some.injEq]
  refine (exactAt _ _ _ inside (Nat.lt_succ_self _)).trans (ArrowUnion.target_iff source target)

theorem check_sound (source target : MonoTy) (checkOK : check source target = some true) :
    Subtype source target := by
  by_cases inFragment : supported target = true
  · exact (check_exact source target inFragment).mp checkOK
  · have outside : ¬rawSupported (ArrowUnion.prepare target) = true := inFragment
    simp [check,outside] at checkOK

end Yulang.Goal.RecordDecision
