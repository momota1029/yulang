import Yulang.GeneralNominalSaturationEvidence

/-!
# Distinguishing visible heads at a fixed point

A syntactic separation test permits several implementations of one role.
At its first input an application to one type pattern cannot translate to a
primitive. Finished inspection therefore certifies a particular nominal
constructor at the lower endpoint. Only its resolved name is compared.
Other arguments, outputs, and where clauses are unconstrained by the test.
-/
namespace Yulang.GeneralNominalSaturationSeparation

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationJournal
open GeneralNominalSaturationEvidence
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (Site SameInputs pointSite)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalRecursiveCandidates (Context report arguments Metadata)
open GeneralNominalRecursiveInspection (Finished inspect inspectMany)
open GeneralNominalInspection (Bounds queries translate)
open CommonNominalFullCarrier (nominal Equivalent subtype_trans)

variable {roles : Roles.RoleDecls} {registry : Registry} {context : Context}
  {state : State roles} {root : Occurrence roles} {model : Assignment}

/-- The catalogue's resolved name is used even if two keys are synonyms. -/
def NominalFirst (registry : Registry) (declaration : Declaration) (name : Nat) : Prop :=
  ∃ key pattern tail descriptor, declaration.normalHead = .app key [pattern] :: tail ∧
    registry.constructors key = some descriptor ∧ descriptor.name = name

def Separated (registry : Registry) : Prop :=
  ∀ first ∈ registry.declarations, ∀ last ∈ registry.declarations,
    first.role = last.role → first.id = last.id ∨
      ∃ a b, NominalFirst registry first a ∧ NominalFirst registry last b ∧ a ≠ b

def lower (q : Occurrence roles) : Option Nat :=
  (List.ofFn q.demand.arguments).head?.map Prod.fst

/-- Repeated site IDs need only preserve the first lower source, not
the whole request or any output targets. -/
def Named (sites : List (Site roles)) : Prop :=
  ∀ first ∈ sites, ∀ last ∈ sites, first.occurrence.identity = last.occurrence.identity →
    lower first.occurrence = lower last.occurrence

private theorem located_head {q : Occurrence roles} {bounds : Bounds context.state}
    {tail : List (Bounds context.state)} (located : arguments context q = some (bounds :: tail)) :
    lower q = some (context.state.base.source bounds.1) := by
  unfold lower
  unfold arguments GeneralNominalCandidates.arguments GeneralCandidateBoundaryParts.locate at located
  cases h : List.ofFn q.demand.arguments with
  | nil => rw [h,List.mapM_nil] at located; cases located
  | cons first rest =>
    rw [h,List.mapM_cons] at located
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,List.cons.injEq] at located
    obtain ⟨_,⟨slot,recorded,other,_,rfl⟩,_,_,rfl,_⟩ := located
    exact congrArg some ((GeneralDictionaryBinderLocations.sourceSlot_exact _ _ slot).mp recorded).symm

private theorem descriptor_name {decl : Declaration} {name : Nat}
    (metadata : Metadata registry context) (head : NominalFirst registry decl name)
    {bounds : List (Bounds context.state)} (done : Finished (report context decl bounds)) :
    ∃ b rest descriptor, bounds = b :: rest ∧ context.state.nominals b.1 = some descriptor ∧
      descriptor.declaration.name = name := by
  obtain ⟨key,pattern,tail,descriptor,first,known,rfl⟩ := head
  rw [metadata.1] at known
  unfold Finished report queries at done
  rw [first,List.map_cons] at done
  cases bounds with
  | nil => simp [inspectMany] at done
  | cons b rest =>
    simp only [inspectMany.eq_2,GeneralNominalRecursiveInspection.Report.append,
      List.append_eq_nil_iff] at done
    have good := And.intro done.1.1 done.2.1.1
    clear done
    rw [translate.eq_7 _ _ _ [pattern] (by simp) (by simp) (by simp) (by simp),known] at good
    dsimp only at good
    split at good
    · rw [inspect.eq_5] at good
      cases observed : context.state.nominals b.1 with
      | none =>
        rw [observed] at good
        cases eq : context.state.view.heads b.1 <;>
          simp [eq,GeneralNominalRecursiveInspection.Report.visit,GeneralNominalRecursiveInspection.block] at good
      | some found =>
        refine ⟨b,rest,found,rfl,observed,?_⟩
        apply Classical.byContradiction; intro different
        simp [observed,different,GeneralNominalRecursiveInspection.Report.visit] at good
    · simp [inspect,GeneralNominalRecursiveInspection.block] at good

/-- This result uses only the independent local instance, not selection.
The real model is preserved when interpreting the first nominal argument. -/
theorem first_nominal {q : Occurrence roles} {key name : Nat} {children : List (Occurrence roles)}
    (instanceRule : GeneralDictionaryRecursiveEvidence.Instance registry context model q key children)
    (checked : Checked registry) {decl : Declaration} (visible : decl ∈ registry.declarations)
    (identity : decl.id = key) (head : NominalFirst registry decl name) :
    ∃ source values, lower q = some source ∧ Equivalent (model source).1 (nominal name values) := by
  have valid := GeneralDictionaryRecursiveEvidence.instance_models _ _ _ _ _ _ instanceRule
  obtain ⟨candidate,member,_,equal,_,bounds,located,done,_,_,metadata,_⟩ := instanceRule
  have same := GeneralDictionaryEmissionPlans.declaration_key_unique registry checked candidate decl
    member visible (equal.trans identity.symm)
  subst candidate
  obtain ⟨b,rest,descriptor,rfl,recorded,rfl⟩ := descriptor_name metadata head done
  obtain ⟨values,_,fits⟩ := GeneralNominalState.nominal_models _ _ valid _ descriptor recorded
  exact ⟨_,values,located_head located,fits⟩

private def point (bounds : Nat × Nat) : Option GeneralNominalRecursiveInspection.Origin :=
  if bounds.1 = bounds.2 then some (.source bounds.1) else none

private theorem point_inputs (q : Occurrence roles) :
    (pointSite q).inputs = (List.ofFn q.demand.arguments).map point := by
  rw [List.map_ofFn]; rfl

private theorem lower_inputs {x y : Occurrence roles}
    (same : SameInputs (· = model) (pointSite x) (pointSite y)) {source : Nat}
    (left : lower x = some source) :
    ∃ target, lower y = some target ∧ Equivalent (model source).1 (model target).1 := by
  have all := same.2
  rw [point_inputs,point_inputs] at all
  unfold lower at left ⊢
  generalize List.ofFn x.demand.arguments = xs at left all
  generalize List.ofFn y.demand.arguments = ys at all ⊢
  cases xs with
  | nil => cases left
  | cons a xs =>
    cases ys with
    | nil => cases all
    | cons b ys =>
      cases all with
      | cons head _ =>
        obtain ⟨_,_,one,two,matched⟩ := head
        unfold point at one two
        split at one <;> cases one
        split at two <;> cases two
        have value : a.1 = source := Option.some.inj left
        subst source
        exact ⟨_,rfl,(matched model rfl).2.2 _ _ (.source _) (.source _)⟩

private theorem transport (checked : Checked registry) (path : Reachable registry context root state)
    (named : Named state.sites) {first last : Site roles}
    (one : first ∈ state.sites) (two : last ∈ state.sites)
    (same : SameDemand state.sites model first.occurrence.identity last.occurrence.identity) :
    first.occurrence.demand.role = last.occurrence.demand.role ∧
      ∀ source, lower first.occurrence = some source →
        ∃ target, lower last.occurrence = some target ∧ Equivalent (model source).1 (model target).1 := by
  let carries := fun id (P : Occurrence roles → Prop) =>
    ∃ site ∈ state.sites, site.occurrence.identity = id ∧ P site.occurrence
  have invariant : ∀ P : Occurrence roles → Prop, (∀ x ∈ state.sites, ∀ y ∈ state.sites,
        (x.occurrence.identity = y.occurrence.identity ∨ SameInputs (· = model) x y) →
         (P x.occurrence ↔ P y.occurrence)) →
      (P first.occurrence ↔ P last.occurrence) := by
    intro P respect
    have holds : ∀ {i j}, SameDemand state.sites model i j → (carries i P ↔ carries j P) := by
      intro i j relation
      induction relation with
      | refl => exact Iff.rfl
      | symm _ ih => exact ih.symm
      | trans _ _ l r => exact l.trans r
      | @inputs x y mx my inputs =>
        have middle := respect x mx y my (.inr inputs)
        constructor
        · rintro ⟨site,member,eq,h⟩
          exact ⟨y,my,rfl,middle.mp ((respect site member x mx (.inl eq)).mp h)⟩
        · rintro ⟨site,member,eq,h⟩
          exact ⟨x,mx,rfl,middle.mpr ((respect site member y my (.inl eq)).mp h)⟩
    constructor
    · intro h
      obtain ⟨site,member,eq,good⟩ := (holds same).mp ⟨first,one,rfl,h⟩
      exact (respect site member last two (.inl eq)).mp good
    · intro h
      obtain ⟨site,member,eq,good⟩ := (holds same).mpr ⟨last,two,rfl,h⟩
      exact (respect site member first one (.inl eq)).mp good
  constructor
  · apply (invariant (fun q => first.occurrence.demand.role = q.demand.role) ?_).mp rfl
    intro x mx y my equal
    exact iff_of_eq (congrArg (fun k => first.occurrence.demand.role = k)
      (equal.elim (same_role checked path mx my) And.left))
  · intro source eq
    refine (invariant (fun q => ∃ t, lower q = some t ∧ Equivalent (model source).1 (model t).1) ?_).mp
      ⟨source,eq,CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
    intro x mx y my equal
    rcases equal with equal | inputs
    · rw [named _ mx _ my equal]
    · have mx' := (reachable_journal path).1 _ mx
      have my' := (reachable_journal path).1 _ my
      rw [mx',my'] at inputs
      constructor
      · rintro ⟨mid,found,equiv⟩
        obtain ⟨target,other,good⟩ := lower_inputs inputs found
        exact ⟨target,other,subtype_trans equiv.1 good.1,subtype_trans good.2 equiv.2⟩
      · rintro ⟨mid,found,equiv⟩
        have reverse : SameInputs (· = model) (pointSite y.occurrence) (pointSite x.occurrence) := by
          refine ⟨inputs.1.symm,?_⟩
          have all := inputs.2
          generalize (pointSite x.occurrence).inputs = xs at all ⊢
          generalize (pointSite y.occurrence).inputs = ys at all ⊢
          induction all with
          | nil => exact .nil
          | cons head _ ih =>
            obtain ⟨a,b,l,r,seen⟩ := head
            refine .cons ⟨b,a,r,l,?_⟩ ih
            intro m valid
            obtain ⟨one,two,agree⟩ := seen m valid
            exact ⟨two,one,fun u v left right =>
              ⟨(agree v u right left).2,(agree v u right left).1⟩⟩
        obtain ⟨target,other,good⟩ := lower_inputs reverse found
        exact ⟨target,other,subtype_trans equiv.1 good.1,subtype_trans good.2 equiv.2⟩

theorem coherent (checked : Checked registry) (path : Reachable registry context root state)
    (separated : Separated registry) (named : Named state.sites) :
    Coherent registry state.sites := by
  intro model first one last two same a b i j xs ys left right
  have shared := transport checked path named one two same
  have l := left
  have r := right
  obtain ⟨d,visible,_,key,role,_⟩ := l
  obtain ⟨e,present,_,other,role',_⟩ := r
  rcases separated d visible e present (role.trans (shared.1.trans role'.symm)) with
    eq | ⟨x,y,hx,hy,ne⟩
  · exact key.symm.trans (eq.trans other)
  · obtain ⟨s,vs,hs,sx⟩ := first_nominal left checked visible key hx
    obtain ⟨t,vt,ht,ty⟩ := first_nominal right checked present other hy
    obtain ⟨t',ht',eq⟩ := shared.2 s hs
    have id := Option.some.inj (ht'.symm.trans ht)
    subst t'
    exact (ne ((CommonNominalFullCarrier.nominal_regular_invariant_exact x y vs vt).mp
      (subtype_trans sx.2 (subtype_trans eq.1 ty.1))).1).elim

end Yulang.GeneralNominalSaturationSeparation
