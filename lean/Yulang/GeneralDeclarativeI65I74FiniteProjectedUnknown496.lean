import Yulang.GeneralDeclarativeI65I74ProjectedBoundTable496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias Knows constructorTag alias_refl alias_symm)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)

structure FiniteProjectedUnknown496 where
  bounds : BoundPairs496
  region : List Nat

def checkMutualInRegion496 (w : FiniteProjectedUnknown496) (e : Nat × Nat) : Bool :=
  if w.bounds.contains (e.2,e.1) then w.region.contains e.1 == w.region.contains e.2 else true

def checkAliasInRegion496 (region : List Nat) (row : Equation) : Bool :=
  match row.right with
  | .variable n => region.contains row.left == region.contains n
  | _ => true

def checkNoConstructorInRegion496 (region : List Nat) (row : Equation) : Bool :=
  if (constructorTag row.right).isSome then !region.contains row.left else true

def checkFiniteProjectedUnknown496 (s : State) (t : Table) (site : Nat)
    (w : FiniteProjectedUnknown496) : Bool :=
  checkBoundClosure496 s w.bounds &&
    (w.region.contains site &&
     (w.bounds.all (checkMutualInRegion496 w) &&
      ((visible t).all (checkAliasInRegion496 w.region) &&
       (visible t).all (checkNoConstructorInRegion496 w.region))))

structure OriginalFiniteUnknownCertificate496 (s : State) (t : Table) (site : Nat)
    (w : FiniteProjectedUnknown496) : Prop where
  closed : BoundClosure496 s w.bounds
  siteIn : site ∈ w.region
  pairAgreement : ∀ a b, (a,b) ∈ w.bounds → (b,a) ∈ w.bounds → (a ∈ w.region ↔ b ∈ w.region)
  aliases : ∀ a b, (⟨a,.variable b⟩ : Equation) ∈ visible t → (a ∈ w.region ↔ b ∈ w.region)
  noHead : ∀ row ∈ visible t, ∀ tag, constructorTag row.right = some tag → row.left ∉ w.region

private theorem contains_eq_iff496 (xs : List Nat) (a b : Nat) :
    (xs.contains a == xs.contains b) = true ↔ (a ∈ xs ↔ b ∈ xs) := by
  rw [← List.contains_iff_mem, ← List.contains_iff_mem]
  cases xs.contains a <;> cases xs.contains b <;>
    decide

theorem check_finite_projected_unknown_exact496 (s : State) (t : Table) (site : Nat)
    (w : FiniteProjectedUnknown496) :
    checkFiniteProjectedUnknown496 s t site w = true ↔ OriginalFiniteUnknownCertificate496 s t site w := by
  simp only [checkFiniteProjectedUnknown496,Bool.and_eq_true,List.all_eq_true,
    check_bound_closure_exact496,List.contains_iff_mem]
  constructor
  · rintro ⟨base,inSite,both,links,none⟩
    refine ⟨base,inSite,?_,?_,?_⟩
    · intro a b f r
      exact (contains_eq_iff496 _ _ _).mp (by
        simpa [checkMutualInRegion496,List.contains_iff_mem,r] using both (a,b) f)
    · intro a b eq
      exact (contains_eq_iff496 _ _ _).mp (by simpa [checkAliasInRegion496] using links _ eq)
    · intro row present tag tagged
      simpa [checkNoConstructorInRegion496,tagged,List.contains_iff_mem] using none _ present
  · intro h
    refine ⟨h.closed,h.siteIn,?_,?_,?_⟩
    · rintro ⟨a,b⟩ present
      by_cases reverse : (b,a) ∈ w.bounds
      · simpa [checkMutualInRegion496,List.contains_iff_mem,reverse] using
          (contains_eq_iff496 _ _ _).mpr (h.pairAgreement a b present reverse)
      · simp [checkMutualInRegion496,reverse]
    · intro row present
      obtain ⟨left,expr⟩ := row
      cases expr with
      | «variable» n => exact (contains_eq_iff496 _ _ _).mpr (h.aliases left n present)
      | primitive | nominal | record | variant | join => rfl
    · intro row present
      cases eq : constructorTag row.right with
      | none => simp [checkNoConstructorInRegion496,eq]
      | some tag => simpa [checkNoConstructorInRegion496,eq,List.contains_iff_mem] using (h.noHead row present tag eq)

theorem finite_unknown_region_preserved_by_projected_alias496 {s : State} {t : Table} {site w}
    (attached : Attached s t) (h : OriginalFiniteUnknownCertificate496 s t site w) {a b}
    (rel : Alias (restriction (support attached)) a b) : a ∈ w.region ↔ b ∈ w.region := by
  induction rel with
  | bounds lo hi =>
    rcases every_bound_is_reflexive_or_in_the_table496 h.closed lo with rfl|first
    · rfl
    rcases every_bound_is_reflexive_or_in_the_table496 h.closed hi with rfl|last
    · rfl
    exact h.pairAgreement _ _ first last
  | forward edge => exact h.aliases _ _ ((visible_iff attached _).mp edge)
  | backward edge => exact (h.aliases _ _ ((visible_iff attached _).mp edge)).symm
  | trans _ _ a b => exact a.trans b

theorem finite_projected_unknown_receipt_is_sound496 {s : State} {t : Table} {site w}
    (attached : Attached s t) (checked : checkFiniteProjectedUnknown496 s t site w = true) :
    ∀ tag, ¬ Knows (restriction (support attached)) site tag := by
  have h := (check_finite_projected_unknown_exact496 s t site w).mp checked
  rintro tag ⟨row,present,alias,tagged⟩
  exact h.noHead row ((visible_iff attached _).mp present) tag tagged
    ((finite_unknown_region_preserved_by_projected_alias496 attached h alias).mp h.siteIn)

def projectedRegionPool496 (s : State) (t : Table) (site : Nat) : List Nat :=
  site :: boundNames496 s ++ (visible t).flatMap fun row =>
    row.left :: (match row.right with | .variable n => [n] | _ => [])

private theorem projected_region_pool_witness_left496 {s : State} {t : Table} {site : Nat}
    {row : Equation} (present : row ∈ visible t) : row.left ∈ projectedRegionPool496 s t site :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨row,present,by simp⟩))

private theorem projected_region_pool_witness_right496 {s : State} {t : Table} {site a b : Nat}
    (present : (⟨a,.variable b⟩ : Equation) ∈ visible t) : b ∈ projectedRegionPool496 s t site :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨a,.variable b⟩,present,by simp⟩))

theorem finite_projected_unknown_receipt_exists496 {s : State} {t : Table} (attached : Attached s t)
    (site : Nat) (none : ∀ tag, ¬ Knows (restriction (support attached)) site tag) :
    ∃ w, checkFiniteProjectedUnknown496 s t site w = true := by
  classical
  obtain ⟨pairs,closed,exactPairs⟩ := exact_finite_normal_bound_table_exists496 s
  let knownAlias := Alias (restriction (support attached))
  let region := (projectedRegionPool496 s t site).filter (fun name => decide (knownAlias site name))
  let w : FiniteProjectedUnknown496 := ⟨pairs,region⟩
  have mem (n : Nat) : n ∈ region ↔ n ∈ projectedRegionPool496 s t site ∧ knownAlias site n := by
    simp [region]
  have agree (a b : Nat) (x : a ∈ projectedRegionPool496 s t site)
      (y : b ∈ projectedRegionPool496 s t site) (edge : knownAlias a b) : a ∈ region ↔ b ∈ region := by
    rw [mem,mem]
    exact ⟨fun h => ⟨y,.trans h.2 edge⟩,fun h => ⟨x,.trans h.2 (alias_symm edge)⟩⟩
  refine ⟨w,(check_finite_projected_unknown_exact496 s t site w).mpr ⟨closed,?_,?_,?_,?_⟩⟩
  · exact (mem site).mpr ⟨List.mem_cons_self,alias_refl site⟩
  · intro a b f r
    obtain ⟨x,y,edge⟩ := (exactPairs a b).mp f
    exact agree a b (List.mem_cons_of_mem _ (List.mem_append_left _ x))
      (List.mem_cons_of_mem _ (List.mem_append_left _ y))
      (.bounds edge ((exactPairs b a).mp r).2.2)
  · intro a b present
    exact agree a b (projected_region_pool_witness_left496 present)
      (projected_region_pool_witness_right496 present) (.forward ((visible_iff attached _).mpr present))
  · intro row present tag tagged inRegion
    exact none tag ⟨row,(visible_iff attached _).mpr present,((mem _).mp inRegion).2,tagged⟩

/-- Completeness is relative to the supplied lawful source/release
table and its executable report data, not reconstruction of that table. -/
theorem finite_projected_unknown_receipt_iff496 {s : State} {t : Table}
    (attached : Attached s t) (site : Nat) :
    (∃ w, checkFiniteProjectedUnknown496 s t site w = true) ↔
      ∀ tag, ¬ Knows (restriction (support attached)) site tag :=
  ⟨fun ⟨_,checked⟩ => finite_projected_unknown_receipt_is_sound496 attached checked,
    finite_projected_unknown_receipt_exists496 attached site⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
