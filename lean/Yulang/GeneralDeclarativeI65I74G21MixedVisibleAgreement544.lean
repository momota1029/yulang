import Yulang.GeneralDeclarativeI65I74G21MixedVisibleValueCompiler544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)

def emptyMixedVisibleEq544 : CheckedMixedVisibleEq544 (fun _ => True) where
  data := ([],[])
  exact := fun m => by simp [MixedVisibleMeaning544,FullUnionPairsHold542,RetainedVisibleValuesHold544]
  retained := fun _ h => by cases h

def checkOriginalMixedVisibleArg544 : (a b : ArgumentTerm Nat) →
    Option (CheckedMixedVisibleEq544 (fun m => evaluate m a = evaluate m b))
  | .row a,.row b =>
    some (transportMixedVisibleEq544 (fun m => by simp [evaluate,sameActualAuthoredRow544])
      (liftPureVisibleEq544 (oneVisibleRow544 a b)))
  | .value a,.value b =>
    if ready : (readMixedVisibleValueEq544 a b).isSome then
      let data := (readMixedVisibleValueEq544 a b).get ready
      have read : readMixedVisibleValueEq544 a b = some data := by
        cases h : readMixedVisibleValueEq544 a b
        · simp [h] at ready
        · simp [data,h]
      let spec := mixed_visible_value_reader_is_exact_and_certifies_every_retained_value_equation544 read
      some ⟨data,fun m => by simpa [evaluate,sameActualAuthoredValue544] using (spec.1 m).symm,spec.2⟩
    else none
  | _,_ => none

def checkOriginalMixedVisibleArgs544 : (as bs : List (ArgumentTerm Nat)) →
    Option (CheckedMixedVisibleEq544 (fun m => as.map (evaluate m) = bs.map (evaluate m)))
  | [],[] => some (transportMixedVisibleEq544 (fun _ => by simp) emptyMixedVisibleEq544)
  | a::as,b::bs => do
    let h ← checkOriginalMixedVisibleArg544 a b
    let t ← checkOriginalMixedVisibleArgs544 as bs
    pure (transportMixedVisibleEq544 (fun _ => by simp only [List.map_cons,List.cons.injEq])
      (mixedVisibleConj544 h t))
  | _,_ => none

def checkOriginalMixedVisiblePair544 (a b : AuthoredNominal) :
    Option (CheckedMixedVisibleEq544 (fun m => a.place = b.place →
      authoredCanonicalValue540 m a = authoredCanonicalValue540 m b)) :=
  if same : a.place = b.place then
    if head : a.tag = b.tag ∧ a.name = b.name then do
      let args ← checkOriginalMixedVisibleArgs544 a.arguments b.arguments
      pure (transportMixedVisibleEq544 (fun m => by
        constructor
        · intro h
          exact congrArg Value.arguments (h same)
        · intro h _
          simp only [authoredCanonicalValue540,head.1,head.2,h]) args)
    else none
  else some (transportMixedVisibleEq544 (fun _ => by simp [same]) emptyMixedVisibleEq544)

def checkAllOriginalMixedVisible544 {A : Type} (P : A → AuthoredAssignment541 → Prop)
    (read : (a : A) → Option (CheckedMixedVisibleEq544 (P a))) :
    (as : List A) → Option (CheckedMixedVisibleEq544 (fun m => ∀ a ∈ as, P a m))
  | [] => some (transportMixedVisibleEq544 (fun _ => by simp) emptyMixedVisibleEq544)
  | a::as => do
    let one ← read a
    let rest ← checkAllOriginalMixedVisible544 P read as
    pure (transportMixedVisibleEq544 (fun m => by
      constructor
      · intro all
        exact ⟨all a (List.Mem.head _),fun x h => all x (List.Mem.tail _ h)⟩
      · rintro ⟨one,rest⟩ b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact one
        · exact rest b hb) (mixedVisibleConj544 one rest))

def readOriginalMixedVisible544 (vs : List AuthoredNominal) :
    Option (CheckedMixedVisibleEq544 (fun m => AuthoredViewAgreement540 m vs)) :=
  checkAllOriginalMixedVisible544 (fun (a : AuthoredNominal) m => ∀ b ∈ vs, a.place = b.place →
    authoredCanonicalValue540 m a = authoredCanonicalValue540 m b)
    (fun a => checkAllOriginalMixedVisible544 _ (checkOriginalMixedVisiblePair544 a) vs) vs

def compileOriginalMixedVisible544 (vs : List AuthoredNominal) : Option MixedVisibleData544 :=
  (readOriginalMixedVisible544 vs).map (·.data)

theorem mixed_visible_reader_partitions_actual_view_agreement_without_assuming_any_value_equal544
    {vs : List AuthoredNominal} {data : MixedVisibleData544}
    (ready : compileOriginalMixedVisible544 vs = some data) :
    (∀ m, MixedVisibleMeaning544 m data ↔ AuthoredViewAgreement540 m vs) ∧
      (∀ p ∈ data.2, visibleValueEqRowIndependent544 p) := by
  obtain ⟨p,_,h⟩ := Option.map_eq_some_iff.mp ready
  subst data
  exact ⟨fun m => (p.exact m).symm,p.retained⟩

end Yulang.G21OriginalKind535
