import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereAuthors580
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.StaticGate580
open GeneralNominalCenteredHeadMatExpressions (Expr application)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open AuthoredInspectQuery456 (compileQuery compileQueries compileApply legacyApply)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)

private theorem no_mode_for_unclassified_rows (rows : List GeneralSourceMetadataRows291.Row)
    (all : ∀ r ∈ rows, r.classification = .unclassified) (k : Nat) :
    GeneralSourceMetadataRows291.primitives ⟨.absent,rows⟩ k = none ∧
    GeneralSourceMetadataRows291.invariants ⟨.absent,rows⟩ k = false := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons r tail ih =>
    have hr := all r List.mem_cons_self
    obtain ⟨hp,hi⟩ := ih (fun s m => all s (List.mem_cons_of_mem _ m))
    simp only [GeneralSourceMetadataRows291.primitives,GeneralSourceMetadataRows291.primitiveRows,
      GeneralSourceMetadataRows291.invariants,GeneralSourceMetadataRows291.invariantRows,
      List.map_cons,GeneralObservedMetadataOverlay290.overlay,hr,
      GeneralSourceMetadataRows291.Class.primitiveValue,
      GeneralSourceMetadataRows291.Class.invariantFlag] at hp hi ⊢
    simp [hp,hi]

/-- The legacy application is missing for all arities on a strictly
static bundle, not just for the nullary item. -/
theorem exact_static_metadata_has_no_legacy_nominal_application {f : File}
    {s : Stage} {core : GeneralDeclarativeI65.State}
    (hMeta : ExactMetadata f s.bundle) (same : core.current.environment.source = s.bundle)
    (k : Nat) (args : List Expr) : legacyApply core k args = none := by
  obtain ⟨hp,hi⟩ := no_mode_for_unclassified_rows s.bundle.declared.rows hMeta.noGuessedConstructorMode k
  have prim : (interpretation core.current.environment.source.snapshot).primitives k = none := by
    rw [same,hMeta.sameSnapshot]
    exact hp
  have inv : (interpretation core.current.environment.source.snapshot).invariantNominal k = false := by
    rw [same,hMeta.sameSnapshot]
    exact hi
  unfold legacyApply application
  cases found : (authoredRegistry core.current).constructors k <;> simp [prim,inv]


open Authors580
open PreparedDeclarations463 (OriginalHead PrecheckedHead CheckedTable)
open SourceSupport502 (AuthoredInputEvent561 AuthoredEquationEvent561)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarations (Declaration)
open Checker408 (Problem)

/-- For exact static source metadata and no installed runtime mode at
this key, even substituting a list of fully decoded argument formulas
does not make the old application available. -/
theorem no_old_app_with_static_bundle_and_no_modes {f : File} {s : Stage}
    {core : GeneralDeclarativeI65.State} (m : ExactMetadata f s.bundle)
    (same : core.current.environment.source = s.bundle) {k : Nat} (blank : core.modes[k]? = none)
    (xs : List Expr) :
    compileApply core k xs = none := by
  unfold compileApply
  rw [exact_static_metadata_has_no_legacy_nominal_application m same k xs]
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | cons y ys => rfl
    | nil =>
      cases found : readUse core.current.environment k 1 with
      | none => rfl
      | some use =>
        cases mode : use.mode <;> simp [mode,blank]

theorem no_applied_old_query_with_static_bundle {f : File} {s : Stage}
    {core : GeneralDeclarativeI65.State} (m : ExactMetadata f s.bundle)
    (same : core.current.environment.source = s.bundle)
    (blank : ∀ k : Nat, core.modes[k]? = none) (k : Nat) (ps : List Pattern) :
    compileQuery core (normalize (.app k ps)) = none := by
  change compileQuery core (.app k (GeneralDeclarationPatterns.normalizeArgs ps)) = none
  simp only [compileQuery]
  cases h : compileQueries core (GeneralDeclarationPatterns.normalizeArgs ps) with
  | none => rfl
  | some xs =>
    exact no_old_app_with_static_bundle_and_no_modes m same (blank k) xs

theorem actual_registry_head_is_an_application {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s)
    {d : Declaration} (registered : d ∈ s.bundle.declarations)
    {pat : Pattern} (inHead : pat ∈ d.head) :
    ∃ k ps, pat = .app k ps := by
  rw [es.bundleDeclarations] at registered
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp registered
  obtain ⟨j,loc⟩ := List.getElem?_of_mem member
  obtain ⟨input,_,written,_,_⟩ := es.exactRegistry j r loc
  obtain ⟨h,shape,head⟩ := written.2.2.1
  have same : pat = h := List.mem_singleton.mp (head ▸ inHead)
  subst pat
  cases wh : input.head with
  | named name =>
    rw [wh] at shape
    obtain ⟨keyIndex,_,rfl⟩ := shape
    exact ⟨_,_,rfl⟩
  | list binder =>
    rw [wh] at shape
    exact ⟨_,_,shape⟩

/-- Every original visible position is covered by the obstruction.
This is not vacuity because the original registry is empty: there
are real lookups. It is the independent compiler gate that is absent. -/
theorem old_original_head_cannot_exist_at_any_actual_static_position
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {s : Stage}
    (es : ExactStage f q c p s) (old : Problem)
    (same : old.state.core.current.environment.source = s.bundle)
    (blank : ∀ k : Nat, old.state.core.modes[k]? = none) : ¬ Nonempty (OriginalHead old) := by
  rintro ⟨head⟩
  have visibleRow := List.mem_of_getElem? head.actualVisible
  unfold GeneralDeclarativeI65.visible at visibleRow
  have registryRow := (List.mem_filter.mp visibleRow).1
  change head.declaration ∈ old.state.core.current.environment.source.declarations at registryRow
  rw [same] at registryRow
  obtain ⟨k,ps,shape⟩ :=
    actual_registry_head_is_an_application es registryRow (List.mem_of_getElem? head.actualHead)
  have compiled := (AuthoredInspectQuery456.compile_query_exact _ _ _).mpr head.compiled
  rw [shape,no_applied_old_query_with_static_bundle es.metadata same blank k ps] at compiled
  contradiction

theorem no_old_authored_input_with_pending_static_child
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {s : Stage}
    (es : ExactStage f q c p s) (i : Nat) (x : Receipt)
    (authors : List (AuthoredEquationEvent561 (pendingProblem p s i x))) :
    ¬ Nonempty (AuthoredInputEvent561 (pendingProblem p s i x) authors) := by
  have impossible := old_original_head_cannot_exist_at_any_actual_static_position es
    (pendingProblem p s i x).old rfl (fun _ => rfl)
  rintro ⟨event⟩
  exact impossible ⟨event.head.orig⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.StaticGate580
