import Yulang.GeneralDeclarativeI65I74SurfaceS3SeedChild578

/-! The actual ordinary item row has a source read, but the old head
compiler does not turn C577's unclassified constructor catalogue into
a nominal interpretation. This proves the old input boundary rather
than filling in modes without source evidence. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.SeedInput578
open SurfaceA1Goal570.Positive Seed577 SeedChild578
open GeneralDeclarativeI65 (frameWhereKids400)
open InputCoordinates475 (StampedRead FirstIs rawAt)
open PreparedDeclarations463
  (CheckedTable PrecheckedHead readPrecheckedHead HeadAddress readOriginalHead
   each_prechecked_head_position_replays)
open SourceSupport502 (focusSource502 OriginalRequest502 AuthoredEquationEvent561 AuthoredInputEvent561)
open RetainedFull445 (FullProblem)
open GeneralDeclarativeInlineTrace331 (Read)
open GeneralDeclarativeLowerKnown321 (alias_refl)

def actualChild : GeneralDeclarativeI65.Request :=
  ((frameWhereKids400 seedFrame)[0]?).get (by rfl)

def childProblem : FullProblem := focusSource502 seedProblem actualChild

theorem child_is_original_request :
    OriginalRequest502 seedProblem.old.state seedProblem.old.root actualChild :=
  .whereChild .root seedFrame (List.mem_of_getElem? (show (frameWhereKids400 seedFrame)[0]? = some actualChild from rfl))

def authors : List (AuthoredEquationEvent561 childProblem) :=
  seedStage.equationSeeds.attach.map fun a =>
    ⟨a.1.ordinal,a.1.row,(seed_reference_has_exact_stage.exactEquationSources a.1 a.2).1⟩

def offer : StampedRead := ⟨1,1,NamedItemRow 10 0⟩

theorem source_item_offer_has_physical_placement :
    ∃ a : AuthoredEquationEvent561 childProblem, authors[offer.author]? = some a ∧
      a.rawOrdinal = offer.raw ∧ a.row = offer.row ∧
      (rawAt childProblem).equations[offer.raw]? = some offer.row ∧ FirstIs 43 [offer] offer := by
  let a := authors[1]
  exact ⟨a,rfl,rfl,rfl,rfl,⟨rfl,[],[],rfl,by simp⟩⟩

/-- A typed Expr read on the actual authored point row. This is not
`readOriginalHead`: it exhibits the data that remains available while
the Pattern-to-Expr stage is blocked. -/
theorem ordinary_item_expression_is_observable :
    Read ⟨(rawAt childProblem).normal,[offer.row]⟩ .actual
      (.variable 43) (.nominal (key 0) []) [] := by
  apply Read.expose (owner := 43) (raw := .nominal (key 0) [])
  · intro n bad
    cases bad
  · exact alias_refl 43
  · exact List.mem_cons_self
  · exact .nominal .nil

def writtenHeadAddress : HeadAddress := ⟨0,0⟩

theorem visible_child_cell_has_actual_seed_head :
    CandidateTape485.rosterCell485 childProblem 0 = some (0,a0) ∧
      a0.head[0]? = some (.app (key 0) []) ∧
      childProblem.root.demand.arguments[0]? = some ⟨43,43,43⟩ := ⟨rfl,rfl,rfl⟩

theorem old_query_missing_despite_original_child_coordinates :
    AuthoredInspectQuery456.compileQuery childProblem.old.state.core (.app (key 0) []) = none ∧
    readOriginalHead childProblem.old writtenHeadAddress = none :=
  ⟨rfl,rfl⟩

theorem no_prechecked_head_at_the_given_original_child
    (t : CheckedTable childProblem.old.state.core.current) :
    readPrecheckedHead (p := childProblem.old) t writtenHeadAddress = none := by
  unfold readPrecheckedHead
  rw [old_query_missing_despite_original_child_coordinates.2]
  rfl

/-- The old read event cannot be recovered at this seat just by
supplying the prepared table or the already-present ordinary item
formula. No source-backed event has been obtained at this address. -/
theorem no_c561_event_at_this_address (e : AuthoredInputEvent561 childProblem authors) :
    e.head.orig.location ≠ writtenHeadAddress := by
  intro addr
  have h := each_prechecked_head_position_replays e.gd e.head
  rw [addr,no_prechecked_head_at_the_given_original_child] at h
  contradiction


private theorem unclassified_flags (rows : List GeneralSourceMetadataRows291.Row)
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

/-- Every exact static C577 metadata table, not just the manual seed
reference, lacks the old nominal interpretation for a nullary head.
This does not prohibit building a later separately justified snapshot. -/
theorem static_metadata_cannot_compile_a_nullary_old_query
    {f : File} {s : Stage} {core : GeneralDeclarativeI65.State}
    (h : ExactMetadata f s.bundle) (same : core.current.environment.source = s.bundle)
    (k : Nat) : AuthoredInspectQuery456.compileQuery core (.app k []) = none := by
  obtain ⟨hp,hi⟩ := unclassified_flags s.bundle.declared.rows h.noGuessedConstructorMode k
  have prim : (GeneralSourceMetadataRows291.interpretation core.current.environment.source.snapshot).primitives k = none := by
    rw [same,h.sameSnapshot]
    exact hp
  have inv : (GeneralSourceMetadataRows291.interpretation core.current.environment.source.snapshot).invariantNominal k = false := by
    rw [same,h.sameSnapshot]
    exact hi
  have legacy : AuthoredInspectQuery456.legacyApply core k [] = none := by
    unfold AuthoredInspectQuery456.legacyApply GeneralNominalCenteredHeadMatExpressions.application
    cases found : (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry core.current).constructors k with
    | none => simp
    | some c => simp [prim,inv]
  simp [AuthoredInspectQuery456.compileQuery,AuthoredInspectQuery456.compileQueries,
    AuthoredInspectQuery456.compileApply,legacy]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.SeedInput578
