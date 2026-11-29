import Yulang.GeneralDeclarativeI65I74G07UnretainedModel509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 State SourceHead AuthoredCandidate CandidateTape
  TapedMatch SelectedHeadOrigin395 NamedMixedOutput401 MixedRhs401 DeepHead)
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Read)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessHeader349 (decl_checked checksDecl)
open GeneralNominalCenteredHeadWFSource (PatternCovered PatternsCovered)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open OpenTail414 (check_raw_demand_cycle_exact496)
open CommonRoleOutermostResolver (All₂ Dictionary)

open GeneralDeclarationPatterns (Pattern substArgs normalize normalizeArgs counted encodeArgs)
open GeneralDeclarativeWitnessChecks349 (identified produced output_only scope_sound)

theorem actual_variant_argument_supplies_generic_descent509 :
    GeneralDeclarationPatterns.StableSmaller parent509.head [.var 9] := by
  intro cap
  unfold GeneralDeclarationPatterns.Smaller
  simp only [parent509,substArgs,Pattern.subst,counted,normalizeArgs,normalize,encodeArgs,Pattern.encode,
    Roles.argsSize,Roles.Term.size,Roles.argsOccurrences,Roles.Term.occurrences]
  exact ⟨by omega,fun _ => by omega⟩

theorem parentChecked509 : DeclarationChecked (authoredRegistry core509.current).constructors
    (authoredRegistry core509.current).roles parent509 := by
  refine ⟨GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
    identified (by decide +kernel),produced (by decide +kernel),
    output_only (by decide +kernel),scope_sound (by decide +kernel),?_,?_,?_,?_,?_⟩
  · apply GeneralNominalCenteredHeadWFSource.declaration_scoped (interpretation := GeneralSourceMetadataRows291.interpretation core509.current.environment.source.snapshot)
    refine ⟨by trivial,?_,?_⟩
    · intro c h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by trivial,fun _ bad => False.elim (List.not_mem_nil bad)⟩
    · intro e h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨⟨[],20⟩,rfl,rfl,.inl ⟨.scalar .int,rfl,rfl⟩⟩,trivial⟩
  · intro c h; obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,rfl⟩
  · intro c h; obtain rfl := List.mem_singleton.mp h
    exact (GeneralDeclarationPatterns.checkSmaller_exact ..).mp (by decide +kernel)
  · intro c h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; exact actual_variant_argument_supplies_generic_descent509

theorem leafChecked509 : DeclarationChecked (authoredRegistry core509.current).constructors
    (authoredRegistry core509.current).roles leaf509 := by
  apply decl_checked (s := core509.current.environment.source)
  · refine ⟨by trivial,?_,?_⟩ <;> (intro _ h; cases h)
  · decide +kernel

def cap509 (i : Nat) : Capture :=
  if i = 7 then ⟨51,51,51⟩
  else if i = 8 then ⟨52,52,52⟩
  else ⟨21,21,21⟩

def parentFrame509 : AuthoredBodyFrame393 core509 root509 :=
  ⟨0,parent509,rfl,List.mem_cons_self,⟨fun _ _ => ⟨70,70,70⟩,fun _ _ => 80⟩,cap509⟩

def leafFrame509 : AuthoredBodyFrame393 core509 child509 :=
  ⟨1,leaf509,rfl,List.mem_cons_self,⟨fun _ _ => ⟨70,70,70⟩,fun _ _ => 80⟩,cap509⟩

def parentHead509 : SourceHead core509 root509 parent509 := by
  refine .ordered cap509 (.cons (.ordinary ⟨⟨.refl _, .refl _⟩,
    .record 20 (.variable 7) (.record 40 (.variable 8) (.variable 9)),rfl,
    .direct (.structural ?_)⟩) (.cons
      (.ordinary ⟨⟨.refl _, .refl _⟩,.variant 60 (.variable 9),rfl,.direct (.structural
        (.variant (child := 21) (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))) (.capture (.refl 21) (.refl 21))))⟩)
      .nil))
  refine .record (l := 51) (r := 4) ?_ (.capture (.refl 51) (.refl 51))
    (.record (l := 52) (r := 21) ?_ (.capture (.refl 52) (.refl 52)) (.capture (.refl 21) (.refl 21)))
  · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr List.mem_cons_self)))))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

def leafHead509 : SourceHead core509 child509 leaf509 := by
  exact .ordered cap509 (.cons (.ordinary ⟨⟨.refl _, .refl _⟩,.variable 10,rfl,
    .direct (.structural (.capture (.refl 21) (.refl 21)))⟩) .nil)

def parentEvent509 : Event problem509.old.state root509 where
  frame := parentFrame509
  head := parentHead509
  outputs i :=
    ⟨.explicit explicit509,
     by have u : i = ⟨0,by decide⟩ := Fin.eq_of_val_eq (show i.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        subst i
        exact .explicit explicit509 List.mem_cons_self rfl,
     plan509,
     by have k := i.isLt; change i.val < 1 at k; have eq : i.val = 0 := by omega
        change atlas509.read root509 0 i (.explicit explicit509) = some plan509
        simp [atlas509,root509,eq],
     .scalar 20 .int use509 mode509,rfl⟩

def leafEvent509 : Event problem509.old.state child509 :=
  ⟨leafFrame509,leafHead509,fun i => Fin.elim0 i⟩

def parentCandidate509 : AuthoredCandidate core509 root509 parent509 :=
  ⟨List.mem_cons_self,coveredParent509,parentChecked509.signature,parentHead509⟩

def leafCandidate509 : AuthoredCandidate core509 child509 leaf509 :=
  ⟨List.mem_cons_self,coveredLeaf509,leafChecked509.signature,leafHead509⟩

def parentTape509 : CandidateTape core509 root509 (GeneralDeclarativeI65.visible core509 root509) :=
  .next (.matched parentCandidate509) .nil
def leafTape509 : CandidateTape core509 child509 (GeneralDeclarativeI65.visible core509 child509) :=
  .next (.matched leafCandidate509) .nil

theorem rootSafe509 : ¬ RootCycle problem509.old.state root509 := by
  intro cycle
  have no : OpenTail414.checkRawDemandCycle496 core509.current.ordinary root509.demand = false := by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cycle))

theorem childSafe509 : ¬ RootCycle problem509.old.state child509 := by
  intro cycle
  have no : OpenTail414.checkRawDemandCycle496 core509.current.ordinary child509.demand = false := by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cycle))

def selectedParent509 : SelectedEvent508 (p := problem509) parentEvent509 :=
  ⟨parentTape509,⟨rootSafe509,rfl,rfl⟩,⟨parentCandidate509,0,0,.here _ _,rfl,rfl⟩,
    rfl,rfl,⟨parentChecked509,fun _ _ => rfl⟩,rootSafe509⟩

def selectedLeaf509 : SelectedEvent508 (p := problem509) leafEvent509 :=
  ⟨leafTape509,⟨childSafe509,rfl,rfl⟩,⟨leafCandidate509,0,1,.here _ _,rfl,rfl⟩,
    rfl,rfl,⟨leafChecked509,fun _ _ => rfl⟩,childSafe509⟩

def fullDict509 : Dictionary := .node 81 [.node 82 []]

def selectedTree509 : OriginalSelectedTree508 problem509 root509 fullDict509 :=
  .node parentEvent509 selectedParent509 (.cons (.node leafEvent509 selectedLeaf509 .nil) .nil)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
