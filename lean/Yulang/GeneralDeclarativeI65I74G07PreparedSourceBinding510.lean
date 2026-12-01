import Yulang.GeneralDeclarativeI65I74G07PinnedSourceEvents510
import Yulang.GeneralDeclarativeWitnessNativePreparation360
import Yulang.GeneralRebaseInstallGrowth277

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeWitnessScopedBindings359 (FrameKey)
open GeneralDeclarativeWitnessNativePreparation360 (Prepared Layout context)
open GeneralDeclarativeWitnessCompiler350 (placed portNames)
open GeneralDeclarativeWitnessLiteral349 (preserves preserves_iff)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEmissionForest322 (Placement)

def PreparedHere510 (p : FullProblem) (key : FrameKey) (layout : Layout) :=
  Prepared p.old.state.core.current.environment key p.old.root.demand layout

def actualPreparedPlacement510 {p key layout} (old : PreparedHere510 p key layout) : Placement :=
  placed (context p.old.state.core.current.environment p.old.root.demand old.impl layout) old.ports

def actualPreparedBindingRow510 {p : FullProblem} {key layout}
    (i : Nat) (old : PreparedHere510 p key layout) : BindingRow510 :=
  ⟨p.old.root,i,key.sourceOrdinal,
   old.impl.inputNames.eraseDups.map fun n =>
     (n,(portNames (context p.old.state.core.current.environment p.old.root.demand old.impl layout) old.ports).input n)⟩

private theorem lookup_named_map510 (cap : Nat → Capture) {ns : List Nat} {n : Nat} (mem : n ∈ ns) :
    (ns.map fun k => (k,cap k)).lookup n = some (cap n) := by
  induction ns with
  | nil => cases mem
  | cons k ks ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · simp
    · by_cases eq : n = k
      · subst k
        simp
      · have ne : (n == k) = false := by simp [eq]
        simp [List.lookup,ne,ih rest]

theorem prepared_binding_reads_the_literal_compiler_triples510 {p : FullProblem} {key layout}
    (i : Nat) (old : PreparedHere510 p key layout) (n : Nat) (lexical : n ∈ old.impl.inputNames) :
    (actualPreparedBindingRow510 i old).values.lookup n =
      some ((portNames (context p.old.state.core.current.environment p.old.root.demand old.impl layout) old.ports).input n) := by
  exact lookup_named_map510 _ (by simpa using lexical)

theorem prepared_source_bindings_have_exact_lexical_domain510 {p : FullProblem} {key layout}
    (i : Nat) (old : PreparedHere510 p key layout) : bindingRowShape510 old.impl (actualPreparedBindingRow510 i old) := by
  have firsts : ((actualPreparedBindingRow510 i old).values.map Prod.fst) = old.impl.inputNames.eraseDups := by
    simp [actualPreparedBindingRow510,List.map_map,Function.comp_def]
  refine ⟨firsts.symm ▸ GeneralRebaseInstallGrowth277.nodup_names _, ?_,?_⟩
  · intro n inside
    rw [prepared_binding_reads_the_literal_compiler_triples510 i old n inside]
    rfl
  · intro n inside
    simpa [firsts] using inside

structure AnchoredPreparedInput510 (p : FullProblem) (i : Nat) (key : FrameKey) (layout : Layout) where
  prior : PreparedHere510 p key layout
  occurrence : key.occurrence = p.old.root.occurrence
  original : OriginalRosterCell485 p i (key.sourceOrdinal,prior.impl)
  wanted : ∀ n ∈ prior.impl.inputNames, n ∈ layout.spans.map Prod.fst
  held : GeneralDeclarativeGrowth327.Extends prior.stage p.old.state.core.current.ordinary

def checkAnchoredPreparedInput510 {p : FullProblem} {i key layout}
    (old : PreparedHere510 p key layout) : Option (AnchoredPreparedInput510 p i key layout) :=
  if oc : key.occurrence = p.old.root.occurrence then
    if roster : rosterCell485 p i = some (key.sourceOrdinal,old.impl) then
      if covered : ∀ n ∈ old.impl.inputNames, n ∈ layout.spans.map Prod.fst then
        if held : preserves old.stage p.old.state.core.current.ordinary = true then
          some ⟨old,oc,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster,covered,
            (preserves_iff ..).mp held⟩
        else none
      else none
    else none
  else none

def prepareAndAnchorSource510 (p : FullProblem) (i : Nat) (key : FrameKey) (layout : Layout) :
    Option (AnchoredPreparedInput510 p i key layout) :=
  (GeneralDeclarativeWitnessNativePreparation360.prepare p.old.state.core.current.environment key p.old.root.demand layout).bind
    checkAnchoredPreparedInput510

theorem anchored_preparation_read_is_exact_for_current_source_and_retained_literals510
    {p : FullProblem} {i key layout} (old : PreparedHere510 p key layout) :
    (checkAnchoredPreparedInput510 (i:=i) old).isSome = true ↔ key.occurrence = p.old.root.occurrence ∧
      OriginalRosterCell485 p i (key.sourceOrdinal,old.impl) ∧
      (∀ n ∈ old.impl.inputNames, n ∈ layout.spans.map Prod.fst) ∧
      GeneralDeclarativeGrowth327.Extends old.stage p.old.state.core.current.ordinary := by
  rw [←roster_cell_reads_exactly_its_two_original_slots485,←preserves_iff]
  unfold checkAnchoredPreparedInput510
  by_cases occ : key.occurrence = p.old.root.occurrence
  · rw [dite_eq_left occ]
    by_cases atRow : rosterCell485 p i = some (key.sourceOrdinal,old.impl)
    · rw [dite_eq_left atRow]
      by_cases all : ∀ n ∈ old.impl.inputNames, n ∈ layout.spans.map Prod.fst
      · rw [dite_eq_left all]
        by_cases kept : preserves old.stage p.old.state.core.current.ordinary = true
        · rw [dite_eq_left kept]
          exact ⟨fun _ => ⟨occ,atRow,all,kept⟩,fun _ => rfl⟩
        · rw [dite_eq_right kept]
          exact ⟨fun bad => by contradiction,fun h => False.elim (kept h.2.2.2)⟩
      · rw [dite_eq_right all]
        exact ⟨fun bad => by contradiction,fun h => False.elim (all h.2.2.1)⟩
    · rw [dite_eq_right atRow]; simp [atRow]
  · rw [dite_eq_right occ]; simp [occ]

def AnchoredPreparedInput510.bindings {p i key layout} (a : AnchoredPreparedInput510 p i key layout) :
    PinnedOriginalInputs510 p.old.root i key.sourceOrdinal a.prior.impl :=
  ⟨actualPreparedBindingRow510 i a.prior,rfl,rfl,rfl,prepared_source_bindings_have_exact_lexical_domain510 i a.prior⟩

theorem exact_prepared_binding_capture_retains_all_original_coordinate_values510 {p i key layout}
    (a : AnchoredPreparedInput510 p i key layout) (n : Nat) (lexical : n ∈ a.prior.impl.inputNames) :
    captureFromBindingRow510 a.bindings.row n =
      (portNames (context p.old.state.core.current.environment p.old.root.demand a.prior.impl layout) a.prior.ports).input n := by
  simp [AnchoredPreparedInput510.bindings,captureFromBindingRow510,
    prepared_binding_reads_the_literal_compiler_triples510 i a.prior n lexical]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
