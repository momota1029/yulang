import Yulang.GeneralDeclarativeI65I74G19TernaryEmission533

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 2800000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarativeI65 (Request)
open GeneralDeclarativeI65.I72
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeI65.I72.MergedOutput439 (intCode tickCode)
open GeneralNominalDemandMerging (Related SameInputs source_same)
open CommonNominalFullCarrier (Ty Equivalent nominal variant subtype_refl subtype_trans)

def firstAt (b : Bool) : WhereAt533 (pre := pre b) (frame b) :=
  ⟨0,by cases b <;> decide +kernel⟩
def nextAt (b : Bool) : WhereAt533 (pre := pre b) (frame b) :=
  ⟨1,by cases b <;> decide +kernel⟩
def noOutputAt (b : Bool) : WhereAt533 (pre := pre b) (frame b) :=
  ⟨2,by cases b <;> decide +kernel⟩

private theorem threeOriginalOrdinals (b : Bool)
    (i : WhereAt533 (pre := pre b) (frame b)) :
    i = firstAt b ∨ i = nextAt b ∨ i = noOutputAt b := by
  have exactLen : (GeneralDeclarativeI65.frameWhereKids400 (frame b)).length = 3 := by
    rw [(old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533 b).2.2.2.1]
    rfl
  have lt : i.val < 3 := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq exactLen)
  have ix : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  exact ix.elim (fun x => .inl (Fin.eq_of_val_eq x)) (fun tail =>
    tail.elim (fun x => .inr (.inl (Fin.eq_of_val_eq x))) (fun x => .inr (.inr (Fin.eq_of_val_eq x))))

def inputView (b : Bool) (i : WhereAt533 (pre := pre b) (frame b)) :
    OriginalInputView533 (authoredRegistry (core b).current).roles (originalKid533 (pre := pre b) (frame b) i) := by
  refine ⟨?_,fun j => some (.source (originalKid533 (pre := pre b) (frame b) i).demand.arguments[j].center),?_⟩
  · rcases threeOriginalOrdinals b i with rfl|rfl|rfl <;> cases b <;> rfl
  · intro out present
    rcases threeOriginalOrdinals b i with rfl|rfl|rfl
    · have q : out ∈ ([⟨6,51⟩] : List GeneralSourceState.Output) := by
        cases b <;> exact present
      cases List.mem_singleton.mp q
      cases b <;> exact ⟨none,rfl⟩
    · have q : out ∈ ([⟨6,52⟩] : List GeneralSourceState.Output) := by
        cases b <;> exact present
      cases List.mem_singleton.mp q
      cases b <;> exact ⟨none,rfl⟩
    · exact (List.not_mem_nil (by cases b <;> exact present)).elim

private theorem exactInputAtEveryWrittenChild (b : Bool)
    (i : WhereAt533 (pre := pre b) (frame b)) :
    SameInputs (inputModels533 (pre b)) (inputView b (firstAt b)).asOldSite (inputView b i).asOldSite := by
  have orig (name : Nat) : Related (inputModels533 (pre b)) (some (.source name)) (some (.source name)) :=
    ⟨.source name,.source name,rfl,rfl,source_same _ name⟩
  rcases threeOriginalOrdinals b i with rfl|rfl|rfl <;>
    cases b <;>
    exact ⟨rfl,.cons (orig 11) (.cons (orig 22) (.cons (orig 33) .nil))⟩

def actualClass (b : Bool) : OriginalClass533 (pre b) root :=
  ⟨frame b,rootHead b,firstAt b,inputView b,fun _ => true,
    fun i => ⟨fun _ => exactInputAtEveryWrittenChild b i,fun _ => rfl⟩,rfl⟩

def expectedRows : List SiteRow := [
  ⟨[500,0],0,0,6,51⟩,⟨[500,1],1,0,6,52⟩]

theorem actual_three_emitted_members_keep_the_empty_child_and_the_two_exact_output_positions533
    (b : Bool) :
    (actualClass b).positions.map Fin.val = [0,1,2] ∧
    (actualClass b).rows = expectedRows := by
  cases b <;> exact ⟨rfl,rfl⟩

def allInt : Ty := .base .int
def boxedInt : Ty := nominal 20 [.inl allInt]
def originalModel : Model :=
  ⟨fun n => ((if n ∈ [10,20,30] then boxedInt else if n = 52 then variant 0 allInt else allInt),
     Common.rowEmpty),fun _ => none,fun _ => none⟩

theorem the_unmerged_ternary_emission_has_a_real_fitting_model533 (b : Bool) :
    FitsFull (pre b) originalModel := by
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,fun _ h => (List.not_mem_nil h).elim⟩
  · intro _ h
    cases b <;> exact (List.not_mem_nil h).elim
  · intro _ h
    cases b <;> exact (List.not_mem_nil h).elim
  · intro eq h
    change eq ∈ (core b).current.ordinary.equations at h
    rw [(old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533 b).2.2.2.2] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ h; cases h
  · intro _ h; cases h

theorem exactly_the_compiler_emitted_named_rows_conflict_in_every_fitting_model533 (b : Bool) :
    ClassConflict533 (actualClass b) := by
  rintro ⟨m,fit,joined⟩
  have theirs := (old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533 b).2.2.2.2
  have left : Equivalent (m.assignment 51).1 allInt := fit.1.1.1.2 leftFact (by change leftFact ∈ (core b).current.ordinary.equations; rw [theirs]; simp)
  have right : Equivalent (m.assignment 52).1 (variant 0 allInt) := fit.1.1.1.2 rightFact (by change rightFact ∈ (core b).current.ordinary.equations; rw [theirs]; simp)
  rw [(actual_three_emitted_members_keep_the_empty_child_and_the_two_exact_output_positions533 b).2] at joined
  have equal : Equivalent (m.assignment 51).1 (m.assignment 52).1 :=
    joined ⟨[500,0],0,0,6,51⟩ (by simp [expectedRows]) ⟨[500,1],1,0,6,52⟩ (by simp [expectedRows]) rfl
  exact GeneralNominalCenteredHeadMatCompletionCollisionPackets.int_not_variant
    ⟨subtype_trans left.2 (subtype_trans equal.1 right.1),
     subtype_trans right.2 (subtype_trans equal.2 left.1)⟩

end Yulang.MergedChild533.TernaryLiteral
