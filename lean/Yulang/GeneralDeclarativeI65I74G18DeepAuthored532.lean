import Yulang.GeneralDeclarativeI65I74G18DeepFixture532

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
open GeneralDeclarationPatterns
open GeneralDeclarations
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessChecks349 (ids identified binds produced lexical output_only names scope_sound)
open GeneralDeclarativeWitnessSignature349 (checks checked_signature)

private abbrev bank := authoredRegistry core.current
private abbrev ctor := bank.constructors

private theorem scopedBox532 : WellScoped ctor (.app 90 []) :=
  ⟨⟨⟨[],90⟩,rfl,rfl⟩,True.intro⟩
private theorem scopedUnary532 {x : Pattern} (payload : WellScoped ctor x) :
    WellScoped ctor (.app 22 [x]) :=
  ⟨⟨⟨[.type],22⟩,rfl,rfl⟩,payload,True.intro⟩

private theorem scopeRoot532 : rootDecl.ConstructorScoped ctor := by
  refine ⟨⟨scopedUnary532 (scopedUnary532 True.intro),True.intro⟩,?_,?_⟩
  · intro c h
    change c ∈ [toMid] at h
    cases List.mem_singleton.mp h
    refine ⟨⟨scopedUnary532 True.intro,True.intro⟩,?_⟩
    intro e h
    change e ∈ [⟨307,32,.var 9⟩] at h
    cases List.mem_singleton.mp h
    exact True.intro
  · intro e h
    change e ∈ [rootEq] at h
    cases List.mem_singleton.mp h
    exact scopedBox532

private theorem scopeMid532 : midDecl.ConstructorScoped ctor := by
  refine ⟨⟨scopedUnary532 True.intro,True.intro⟩,?_,?_⟩
  · intro c h
    change c ∈ [toLeaf] at h
    cases List.mem_singleton.mp h
    refine ⟨True.intro,?_⟩
    intro e h
    change e ∈ [⟨305,33,.var 9⟩] at h
    cases List.mem_singleton.mp h
    exact True.intro
  · intro e h
    change e ∈ [midEq] at h
    cases List.mem_singleton.mp h
    exact scopedBox532

private theorem scopeLeaf532 : leafDecl.ConstructorScoped ctor := by
  refine ⟨True.intro,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro e h
  change e ∈ [leafEq] at h
  cases List.mem_singleton.mp h
  exact scopedBox532

theorem nested_nominal_and_nullary_where_descent_are_stable_under_all_captures532 :
    StableSmaller rootDecl.head toMid.arguments ∧ StableSmaller midDecl.head toLeaf.arguments := by
  constructor
  · intro capture
    constructor
    · simp [rootDecl,toMid,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
        encodeArgs,Pattern.encode,Roles.argsSize,Roles.Term.size]
    · intro name
      simp [rootDecl,toMid,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
        encodeArgs,Pattern.encode,Roles.argsOccurrences,Roles.Term.occurrences]
  · intro capture
    constructor
    · simp [midDecl,toLeaf,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
        encodeArgs,Pattern.encode,Roles.argsSize,Roles.Term.size]
      omega
    · intro name
      simp [midDecl,toLeaf,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
        encodeArgs,Pattern.encode,Roles.argsOccurrences,Roles.Term.occurrences]

private theorem checkedData532 (d : Declaration)
    (okSig : checks env.source.roles d = true)
    (okIds : ids d = true) (okBind : binds d = true)
    (okLexical : lexical d = true) (okNames : names d = true)
    (coveredConstructors : d.ConstructorScoped ctor)
    (descent : ∀ c ∈ d.requirements,
      CountsCovered d.head c.arguments ∧ Smaller d.head c.arguments ∧
      ConservativeSmaller d.head c.arguments ∧ StableSmaller d.head c.arguments) :
    DeclarationChecked bank.constructors bank.roles d :=
  ⟨checked_signature okSig,identified okIds,produced okBind,output_only okLexical,scope_sound okNames,coveredConstructors,
    fun c h => (descent c h).1,fun c h => (descent c h).2.1,
    fun c h => (descent c h).2.2.1,fun c h => (descent c h).2.2.2⟩

/-- The three declarations are independently checked. The old finite
stableSchema remains intentionally narrower than this semantic proof. -/
theorem original_nested_declarations_have_a_checked_registry532 : Checked bank := by
  refine ⟨by decide +kernel,?_⟩
  intro d h
  change d ∈ [rootDecl,midDecl,leafDecl] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · refine checkedData532 rootDecl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) scopeRoot532 ?_
    intro c h
    change c ∈ [toMid] at h
    cases List.mem_singleton.mp h
    exact ⟨⟨rfl,rfl⟩,(checkSmaller_exact ..).mp rfl,rfl,
      nested_nominal_and_nullary_where_descent_are_stable_under_all_captures532.1⟩
  · refine checkedData532 midDecl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) scopeMid532 ?_
    intro c h
    change c ∈ [toLeaf] at h
    cases List.mem_singleton.mp h
    exact ⟨⟨rfl,rfl⟩,(checkSmaller_exact ..).mp rfl,rfl,
      nested_nominal_and_nullary_where_descent_are_stable_under_all_captures532.2⟩
  · exact checkedData532 leafDecl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) scopeLeaf532 (fun _ h => (List.not_mem_nil h).elim)

theorem all_three_original_declarations_have_their_available_modes532 :
    GeneralDeclarativeWitnessModeCoverage357.checkDecl env rootDecl = true ∧
    GeneralDeclarativeWitnessModeCoverage357.checkDecl env midDecl = true ∧
    GeneralDeclarativeWitnessModeCoverage357.checkDecl env leafDecl = true :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
