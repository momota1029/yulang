import Yulang.GeneralDeclarativeI65I74SourceSupplyCandidateCatalogue503
import Yulang.GeneralDeclarativeI65I74SourceSupplyProbeLeaves503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessOrigins350
open G06Scope498
open OpenTail414 (exactExpressionHead496)

def derivedClashKeysAtArgument503 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat)
    (d : Declaration) (j : Nat) : List G06ConflictKey498 :=
  match d.head[j]?,p.old.root.demand.arguments[j]? with
  | some pat,some arg =>
    let cur := p.old.state.core.current
    match translate (authoredRegistry cur).constructors
        (interpretation cur.environment.source.snapshot) pat with
    | none => []
    | some code =>
      (conservativeProbeNames503 cur.ordinary.equations (.variable arg.center)).flatMap fun site =>
        ((sourceSubexpressions503 code).filterMap exactExpressionHead496).flatMap fun want =>
          (GeneralDeclarativeWitnessOrigins350.visible s.table).filterMap fun row =>
            (exactExpressionHead496 row.right).map fun found =>
              ⟨i,ord,j,captureKey498 arg,site,row,want,found⟩
  | _,_ => []

def sourceClashKeySuperset503 {p : FullProblem} (s : SourceLedger502 p) : List G06ConflictKey498 :=
  (sourceRosterCatalogue503 p).flatMap fun (i,ord,d) =>
    (List.range d.head.length).flatMap (derivedClashKeysAtArgument503 s i ord d)

theorem all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (fact : KnownClash502 s key) :
    key ∈ sourceClashKeySuperset503 s := by
  obtain ⟨d,pat,arg,code,expected,path,roster,headAt,argAt,names,compiled,written,want,
    physical,backed,_,found,_⟩ := fact
  have hpos : key.headArgument < d.head.length := (List.getElem?_eq_some_iff.mp headAt).choose
  refine List.mem_flatMap.mpr ⟨(key.index,key.ordinal,d),
    (original_roster_cell_is_exactly_a_catalogue_entry503 ..).mpr roster,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨key.headArgument,List.mem_range.mpr hpos,?_⟩
  simp only [derivedClashKeysAtArgument503,headAt,argAt,compiled]
  apply List.mem_flatMap.mpr
  refine ⟨key.originalSite,each_probed_physical_name_lies_in_the_finite_original_name_envelope503 physical,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨key.expected,List.mem_filterMap.mpr
    ⟨expected,a_pure_written_probe_only_reaches_subexpressions_of_its_own_code503 written,want⟩,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨key.equation,(s.visible _).mpr backed,?_⟩
  rw [found]
  simp only [Option.map_some,Option.some.injEq]
  cases key
  simp_all [captureKey498]

def chooseClashCatalogue503 {p : FullProblem} (s : SourceLedger502 p)
    (select : G06ConflictKey498 → Bool) : List (G06ConflictKey498 × List Nat) :=
  ((sourceClashKeySuperset503 s).filter select).map (fun key => (key,[]))

theorem any_exact_key_classifier_compiles_to_the_existing_positive_conflict_reader503
    {p : FullProblem} (s : SourceLedger502 p) (select : G06ConflictKey498 → Bool)
    (exact : ∀ key ∈ sourceClashKeySuperset503 s, select key = true ↔ KnownClash502 s key)
    (key : G06ConflictKey498) (token : List Nat) :
    readClashReceipt502 (chooseClashCatalogue503 s select) key token = true ↔
      KnownClash502 s key ∧ token = [] := by
  simp only [readClashReceipt502,decide_eq_true_eq]
  constructor
  · intro there
    obtain ⟨other,found,eq⟩ := List.mem_map.mp there
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have registered := List.mem_filter.mp found
    exact ⟨(exact _ registered.1).mp registered.2,rfl⟩
  · rintro ⟨meaning,rfl⟩
    have bounded := all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s key meaning
    exact List.mem_map.mpr ⟨key,List.mem_filter.mpr ⟨bounded,(exact key bounded).mpr meaning⟩,rfl⟩

noncomputable def sourceClashCatalogue503 {p : FullProblem} (s : SourceLedger502 p) :
    List (G06ConflictKey498 × List Nat) := by
  classical
  exact chooseClashCatalogue503 s fun key => decide (KnownClash502 s key)

theorem every_independent_ledger_has_an_exact_finite_positive_clash_catalogue503
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat) :
    readClashReceipt502 (sourceClashCatalogue503 s) key token = true ↔
      KnownClash502 s key ∧ token = [] := by
  classical
  exact any_exact_key_classifier_compiles_to_the_existing_positive_conflict_reader503 s _
    (fun _ _ => by simp) key token

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
