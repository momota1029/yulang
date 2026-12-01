import Yulang.GeneralNominalDemandMerging
import Yulang.GeneralDeclarativeI65I74MergedOutputEntry439

/-! Output-class algebra; no choice of the
representative. Address rows are never removed by the sparse equations. -/
namespace Yulang.MergedChild533
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent subtype_trans)
open PresenceNormalForm (Atom All)
open GeneralNominalAllocation (equations)

structure SiteRow where
  occurrence : List Nat
  clauseOrdinal : Nat
  outputOrdinal : Nat
  name : Nat
  target : Nat

def ExactClass (model : Assignment) (rows : List SiteRow) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, a.name = b.name →
    Equivalent (model a.target).1 (model b.target).1

def exactPairAtoms (rows : List SiteRow) : List (Atom Nat) :=
  rows.flatMap fun a => rows.flatMap fun b =>
    if a.name = b.name then equations a.target (.var b.target) else []

def suppliedClassStar (representative : Nat → Option SiteRow)
    (rows : List SiteRow) : List (Atom Nat) :=
  rows.flatMap fun a => match representative a.name with
  | none => []
  | some b => equations a.target (.var b.target)

def IsOriginalRepresentative (rep : Nat → Option SiteRow) (rows : List SiteRow) : Prop :=
  ∀ a ∈ rows, ∃ b, rep a.name = some b ∧ b ∈ rows ∧ b.name = a.name

theorem exact_original_pair_atoms_model_all_same_name_rows
    (m : Assignment) (rows : List SiteRow) :
    All CommonNominalFullCarrier.model m (exactPairAtoms rows) ↔ ExactClass m rows := by
  constructor
  · intro fits a ha b hb same
    apply (GeneralNominalCaptureMerges.equations_exact m a.target (.var b.target)).mp
    intro atom found
    exact fits atom (List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,by simpa [same]⟩⟩)
  · intro fits atom found
    obtain ⟨a,ha,remaining⟩ := List.mem_flatMap.mp found
    obtain ⟨b,hb,link⟩ := List.mem_flatMap.mp remaining
    by_cases equal : a.name = b.name
    · have found : atom ∈ equations a.target (.var b.target) := by simpa [equal] using link
      exact (GeneralNominalCaptureMerges.equations_exact m a.target (.var b.target)).mpr
        (fits a ha b hb equal) atom found
    · simp [equal] at link

theorem same_name_star_and_full_pairs_have_exactly_same_model_constraints
    (m : Assignment) (rows : List SiteRow) (rep : Nat → Option SiteRow)
    (original : IsOriginalRepresentative rep rows) :
    All CommonNominalFullCarrier.model m (suppliedClassStar rep rows) ↔
    All CommonNominalFullCarrier.model m (exactPairAtoms rows) := by
  rw [exact_original_pair_atoms_model_all_same_name_rows]
  constructor
  · intro star a ha b hb eq
    obtain ⟨r,atR,_,_⟩ := original a ha
    have atB : rep b.name = some r := by rw [← eq]; exact atR
    have link (c : SiteRow) (atC : c ∈ rows) (own : rep c.name = some r) :
        Equivalent (m c.target).1 (m r.target).1 := by
      apply (GeneralNominalCaptureMerges.equations_exact m c.target (.var r.target)).mp
      intro atom found
      exact star atom (List.mem_flatMap.mpr ⟨c,atC,by simpa [own] using found⟩)
    have aa := link a ha atR
    have bb := link b hb atB
    exact ⟨subtype_trans aa.1 bb.2,subtype_trans bb.1 aa.2⟩
  · intro pair atom found
    obtain ⟨a,atA,uses⟩ := List.mem_flatMap.mp found
    obtain ⟨b,here,atB,eq⟩ := original a atA
    exact (GeneralNominalCaptureMerges.equations_exact m a.target (.var b.target)).mpr
      (pair a atA b atB eq.symm) atom (by simpa [here] using uses)

theorem any_checked_original_same_output_pair_with_different_values_rules_out_the_whole_star
    (m : Assignment) (rows : List SiteRow) (rep : Nat → Option SiteRow)
    (original : IsOriginalRepresentative rep rows)
    {a b : SiteRow} (ha : a ∈ rows) (hb : b ∈ rows) (same : a.name = b.name)
    (conflict : ¬ Equivalent (m a.target).1 (m b.target).1) :
    ¬ All CommonNominalFullCarrier.model m (suppliedClassStar rep rows) := by
  intro fits
  apply conflict
  exact (exact_original_pair_atoms_model_all_same_name_rows m rows).mp
    ((same_name_star_and_full_pairs_have_exactly_same_model_constraints m rows rep original).mp fits)
      a ha b hb same

namespace OldConflict
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72
open MergedOutput439 (Original439)

def origLeft {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) : SiteRow :=
  ⟨q.occurrence ++ [0],0,0,a.outName,a.leftCell⟩
def origRight {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) : SiteRow :=
  ⟨q.occurrence ++ [1],1,0,a.outName,a.rightCell⟩
def oldRows {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) : List SiteRow :=
  [origLeft a,origRight a]
def oldRep {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) (n : Nat) : Option SiteRow :=
  if n = a.outName then some (origLeft a) else none

theorem old_C439_two_real_where_locations_have_one_existing_name_representative
    {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) :
    IsOriginalRepresentative (oldRep a) (oldRows a) := by
  intro row hit
  change row ∈ [origLeft a,origRight a] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · exact ⟨origLeft a,by simp [oldRep,origLeft],by simp [oldRows],rfl⟩
  · exact ⟨origLeft a,by simp [oldRep,origRight],by simp [oldRows],rfl⟩

theorem actual_C439_conflict_still_blocks_every_old_fit_with_the_star_equations
    {s : I72.State} {q : GeneralDeclarativeI65.Request} (a : Original439 s q) (m : I72.Model) (fit : I72.Fits s m) :
    ¬ All CommonNominalFullCarrier.model m.assignment (suppliedClassStar (oldRep a) (oldRows a)) := by
  apply any_checked_original_same_output_pair_with_different_values_rules_out_the_whole_star
    (a := origLeft a) (b := origRight a) _ _ _ (old_C439_two_real_where_locations_have_one_existing_name_representative a)
    (by simp [oldRows]) (by simp [oldRows]) rfl
  exact (MergedOutput439.producer_rows_give_separate_meanings_and_merge_conflicts439 a m fit).conflict

end OldConflict

end Yulang.MergedChild533
