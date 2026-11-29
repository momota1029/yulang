import Yulang.GeneralDeclarativeI65I74G06LiteralOwnerTransition501
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Available Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Table Attached visible)
open OpenTail414 (intRow)
open OpenTail414.SpecX4 (lowerViaOutputAlias495 lowerOrdinaryValue495 realUpperTail494 realCenterTail494)

def pairedWritten501 : List Equation :=
  [intRow 4,realUpperTail494,realCenterTail494]

def pairedTable501 (released : List Nat) : Table :=
  ⟨pairedWritten501,[(lowerViaOutputAlias495,77),(lowerOrdinaryValue495 99,88)],released⟩

def pairedCompletion501 (releaseLink releaseShape : Bool) (owner : Nat) : Prop :=
  (owner = 77 ∧ releaseLink = true) ∨ (owner = 88 ∧ releaseShape = true)

def pairedProvenance501 (row : Equation) : GeneralDeclarativeOrigins321.Origin → Prop
  | .source => row ∈ pairedWritten501
  | .output owner =>
      (owner = 77 ∧ row = lowerViaOutputAlias495) ∨ (owner = 88 ∧ row = lowerOrdinaryValue495 99)

def paired_original_rows_are_physically_present501 (released : List Nat) :
    Attached (example500 .none).old.state.core.current.ordinary (pairedTable501 released) := by
  constructor
  · intro row actual
    change row ∈ pairedWritten501 at actual
    simp only [pairedWritten501,List.mem_cons,List.not_mem_nil,or_false] at actual
    rcases actual with rfl|rfl|rfl <;> decide +kernel
  · intro pair actual
    change pair ∈ [(lowerViaOutputAlias495,77),(lowerOrdinaryValue495 99,88)] at actual
    simp only [List.mem_cons,List.not_mem_nil,or_false] at actual
    rcases actual with rfl|rfl <;> decide +kernel

def pairedSupport501 (releaseLink releaseShape : Bool) :
    Supported (example500 .none).old.state.core.current.ordinary (pairedCompletion501 releaseLink releaseShape) where
  derivesFrom := pairedProvenance501
  ordinary := by
    intro row origin given
    have attached := paired_original_rows_are_physically_present501 []
    cases origin with
    | source => exact attached.authored given
    | output owner =>
      rcases given with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact attached.produced _ List.mem_cons_self
      · exact attached.produced _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    (releaseLink releaseShape : Bool) (released : List Nat)
    (link : 77 ∈ released ↔ releaseLink = true) (shape : 88 ∈ released ↔ releaseShape = true) :
    G06SupportExact498 (pairedSupport501 releaseLink releaseShape) (pairedTable501 released) := by
  have attached := paired_original_rows_are_physically_present501 released
  refine ⟨⟨attached⟩,?_,?_⟩
  · intro pair present
    change pair ∈ [(lowerViaOutputAlias495,77),(lowerOrdinaryValue495 99,88)] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl
    · simpa [pairedCompletion501,pairedTable501] using link
    · simpa [pairedCompletion501,pairedTable501] using shape
  · intro row
    rw [← GeneralDeclarativeWitnessOrigins350.visible_iff attached,backed_iff,backed_iff]
    constructor
    · rintro ⟨which,actual,ready⟩
      cases ready with
      | source => exact ⟨.source,actual,.source⟩
      | @completed owner ownerDone =>
        change (row,owner) ∈ [(lowerViaOutputAlias495,77),(lowerOrdinaryValue495 99,88)] at actual
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at actual
        rcases actual with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨.output 77,.inl ⟨rfl,rfl⟩,.completed (.inl ⟨rfl,link.mp ownerDone⟩)⟩
        · exact ⟨.output 88,.inr ⟨rfl,rfl⟩,.completed (.inr ⟨rfl,shape.mp ownerDone⟩)⟩
    · rintro ⟨which,actual,ready⟩
      cases ready with
      | source => exact ⟨.source,actual,.source⟩
      | @completed owner ownerDone =>
        rcases actual with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · have done : releaseLink = true := by simpa [pairedCompletion501,pairedTable501] using ownerDone
          exact ⟨.output 77,List.mem_cons_self,.completed (link.mpr done)⟩
        · have done : releaseShape = true := by simpa [pairedCompletion501,pairedTable501] using ownerDone
          exact ⟨.output 88,List.mem_cons_of_mem _ List.mem_cons_self,.completed (shape.mpr done)⟩

def runPaired501 (released : List Nat) (ready : Bool) : Bool :=
  checkG06ConcreteEnvelope499 (example500 .none) (pairedTable501 released) (receipt500 .none)
    (fun _ _ => false) (.inr (g06AvailabilityReport500 ready (site500 .none).key)) (.inr packet500)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
