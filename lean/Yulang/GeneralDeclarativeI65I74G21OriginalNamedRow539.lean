import Yulang.GeneralDeclarativeI65I74G21RowPathWitness539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Core.PresenceGeneration (RowTerm)

structure OriginalRowSite539 (p : Nat) where
  source : NativeSiteWire537 p
  ordinal : Nat
  name : Nat

def readOriginalNamedRow539 (s : State) (pos : Positions p) (site : OriginalRowSite539 p) :
    Option ObservedOperand537 := do
  let full ← readNativeSiteWire537 s pos site.source
  let op ← full.args[site.ordinal]?
  if op.typed.ordinal = site.ordinal ∧
      readDirectLogicalOperand537 op = some (.effectRow site.name)
  then some op else none

def ExactOriginalNamedRow539 (s : State) (pos : Positions p) (site : OriginalRowSite539 p)
    (op : ObservedOperand537) : Prop :=
  ∃ full, ExactNativeSiteWire537 s pos site.source full ∧
    full.args[site.ordinal]? = some op ∧ op.typed.ordinal = site.ordinal ∧
    ExactDirectLogicalOperand537 op (.effectRow site.name)

theorem actual_named_row_is_replayed_at_its_original_source_and_kind539
    {s : State} {pos : Positions p} {site : OriginalRowSite539 p} {op : ObservedOperand537} :
    readOriginalNamedRow539 s pos site = some op ↔ ExactOriginalNamedRow539 s pos site op := by
  constructor
  · intro yes
    unfold readOriginalNamedRow539 at yes
    obtain ⟨full,pre,after⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨observed,ordinal,done⟩ := Option.bind_eq_some_iff.mp after
    split at done
    · rename_i checked
      cases Option.some.inj done
      exact ⟨full,full_native_observation_is_exact_without_dropping_any_original_slot537.mp pre,
        ordinal,checked.1,direct_qualified_operand_is_exactly_the_written_lower_reference537.mp checked.2⟩
    · cases done
  · rintro ⟨full,native,ordinal,tag,row⟩
    have original := full_native_observation_is_exact_without_dropping_any_original_slot537.mpr native
    have typed := direct_qualified_operand_is_exactly_the_written_lower_reference537.mpr row
    simp [readOriginalNamedRow539,readNativeSiteWire537,original,ordinal,tag,typed]

def checkSourceNamedRowEq539 (s : State) (pos : Positions p) (a b : OriginalRowSite539 p)
    (wire : RowEqWire539) : Bool :=
  ((readOriginalNamedRow539 s pos a).isSome && (readOriginalNamedRow539 s pos b).isSome) &&
    checkRowEquality539 (normalAtoms537 s) (.named a.name) (.named b.name) wire

theorem source_row_equality_relates_the_two_real_written_lower_row_terms_in_every_fit539
    {s : State} {pos : Positions p} {a b : OriginalRowSite539 p} {w : RowEqWire539}
    (verified : checkSourceNamedRowEq539 s pos a b w = true) :
    ∃ x y, ExactOriginalNamedRow539 s pos a x ∧ ExactOriginalNamedRow539 s pos b y ∧
      x.typed.lowerArg = .inr (.point (.var a.name)) ∧
      y.typed.lowerArg = .inr (.point (.var b.name)) ∧
      ∀ m, Fits s m → (m.assignment a.name).2 = (m.assignment b.name).2 := by
  have h := Bool.and_eq_true_iff.mp verified
  have both := Bool.and_eq_true_iff.mp h.1
  have first := both.1
  have second := both.2
  have same := h.2
  cases aRead : readOriginalNamedRow539 s pos a with
  | none => rw [aRead] at first; cases first
  | some x =>
    cases bRead : readOriginalNamedRow539 s pos b with
    | none => rw [bRead] at second; cases second
    | some y =>
      have xa := actual_named_row_is_replayed_at_its_original_source_and_kind539.mp aRead
      have yb := actual_named_row_is_replayed_at_its_original_source_and_kind539.mp bRead
      have ⟨_,_,_,_,fx⟩ := xa
      have ⟨_,_,_,_,fy⟩ := yb
      exact ⟨x,y,xa,yb,fx.2.1,fy.2.1,
        fun m fit => accepted_paired_row_paths_certify_equality_not_a_chosen_row_value539 same m fit⟩

end Yulang.G21OriginalKind535
