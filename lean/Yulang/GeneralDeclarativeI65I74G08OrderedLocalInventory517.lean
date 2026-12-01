import Yulang.GeneralDeclarativeI65I74G08SupportedLocalReport517

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeHead320 (Equation)

def checkSupportedPlainInventory517 (s : I72.State) (q : I72.Request)
    (rows : List Equation) (declaration : Nat) :
    List LocalPlainWholeReport517 → List LocalPlainWholeWitness517 → Bool
  | [],[] => true
  | r::rs,w::ws => (r.declaration == declaration) &&
    checkVisibleLocalPlain517 s q rows r w && checkSupportedPlainInventory517 s q rows declaration rs ws
  | _,_ => false

/-- An inventory explicitly names the argument sites to be checked, with
one unfiltered declaration ordinal for every site. It does not say
that all other arguments match or that any candidate was selected. -/
def IndependentPlainInventory517 (s : I72.State) (q : I72.Request) (rows : List Equation)
    (declaration : Nat) (reports : List LocalPlainWholeReport517) : Prop :=
  ∀ r ∈ reports, r.declaration = declaration ∧
    ∃ a : OriginalPlainWholeJudgment517 s q r,
      ∀ eq ∈ requiredWholeRows517 r.tag a.arg a.payload a.first a.second, eq ∈ rows

theorem accepted_original_plain_inventory_has_the_same_number_of_literally_ordered_receipts517
    (s : I72.State) (q : I72.Request) (rows : List Equation) (declaration : Nat)
    (reports : List LocalPlainWholeReport517) (w : List LocalPlainWholeWitness517)
    (yes : checkSupportedPlainInventory517 s q rows declaration reports w = true) :
    w.length = reports.length ∧ IndependentPlainInventory517 s q rows declaration reports := by
  induction reports generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,fun _ no => False.elim (List.not_mem_nil no)⟩
    | cons => simp [checkSupportedPlainInventory517] at yes
  | cons r rest ih =>
    cases w with
    | nil => simp [checkSupportedPlainInventory517] at yes
    | cons h tail =>
      simp only [checkSupportedPlainInventory517,Bool.and_eq_true_iff,beq_iff_eq] at yes
      obtain ⟨len,follow⟩ := ih tail yes.2
      refine ⟨by simp [len],?_⟩
      intro query inside
      rcases List.mem_cons.mp inside with rfl|more
      · exact ⟨yes.1.1,
          (supported_plain_report_is_exactly_the_independent_judgment_with_its_same_rows_visible517
            s q rows query).mp ⟨h,yes.1.2⟩⟩
      · exact follow query more

theorem independent_plain_argument_inventory_has_its_same_original_ordered_witness_list517
    (s : I72.State) (q : I72.Request) (rows : List Equation) (declaration : Nat)
    (reports : List LocalPlainWholeReport517) (source : IndependentPlainInventory517 s q rows declaration reports) :
    ∃ w, checkSupportedPlainInventory517 s q rows declaration reports w = true := by
  induction reports with
  | nil => exact ⟨[],rfl⟩
  | cons r rest ih =>
    obtain ⟨ordinal,actual⟩ := source r List.mem_cons_self
    obtain ⟨one,checked⟩ :=
      (supported_plain_report_is_exactly_the_independent_judgment_with_its_same_rows_visible517
        s q rows r).mpr actual
    obtain ⟨tail,other⟩ := ih (fun row there => source row (List.mem_cons_of_mem _ there))
    exact ⟨one::tail,by simp [checkSupportedPlainInventory517,ordinal,checked,other]⟩

theorem exact_supported_argument_inventory_is_not_a_singleton_only_reader517
    (s : I72.State) (q : I72.Request) (rows : List Equation) (declaration : Nat)
    (reports : List LocalPlainWholeReport517) :
    (∃ w, checkSupportedPlainInventory517 s q rows declaration reports w = true) ↔
      IndependentPlainInventory517 s q rows declaration reports :=
  ⟨fun ⟨w,yes⟩ => (accepted_original_plain_inventory_has_the_same_number_of_literally_ordered_receipts517
    s q rows declaration reports w yes).2,
    independent_plain_argument_inventory_has_its_same_original_ordered_witness_list517
      s q rows declaration reports⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
