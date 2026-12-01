import Yulang.GeneralDeclarativeI65I74G21OldPriorityBoundary535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Registry)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse SourceMode)
open GeneralNominalCenteredHeadMatExpressions (translate translateMany application)
open GeneralDeclarationPatterns (Constructors Pattern normalize)
open GeneralSourceMetadataRows291 (interpretation primitives invariants)

/-- The checked layout is an actual declared source layout, never an
old centered primitive or untyped invariant default. -/
theorem authentic_layout_reads_a_declared_use {e table key arity}
    (valid : authenticLayout e table key arity = true) :
    ∃ (u : Use e key arity) (ps : List CommonDeclaredNominalInspection.Parameter),
      readUse e key arity = some u ∧ u.mode = .declared ps ∧ table[key]? = some ps := by
  cases found : readUse e key arity with
  | none => simp [authenticLayout,found] at valid
  | some use =>
    cases mode : use.mode with
    | primitive => simp [authenticLayout,found,mode] at valid
    | invariant => simp [authenticLayout,found,mode] at valid
    | declared params =>
      exact ⟨use,params,rfl,mode,by simpa [authenticLayout,found,mode] using valid⟩

theorem genuinely_declared_mode_does_not_use_the_old_centered_application
    {e : Environment} {key : Nat} {ps}
    (semantic : SourceMode e key (.declared ps)) (cat : Constructors) (args : List Pattern) :
    translate cat (interpretation e.source.snapshot) (.app key args) = none := by
  cases semantic with
  | declared _ noPrimitive noOldInvariant =>
    rw [translate]
    cases got : translateMany cat (interpretation e.source.snapshot) args with
    | none => rfl
    | some code =>
      change application cat (interpretation e.source.snapshot) key code = none
      unfold application
      cases known : cat key with
      | none => simp
      | some ctor =>
        simp [interpretation,noPrimitive,noOldInvariant]

theorem the_positive_mixed_projector_does_not_overlap_the_old_centered_translator
    {s q w tape output}
    (ok : projectOriginalMixedHead s q w tape = some output) (cat : Constructors) :
    ∃ a : OriginalKindInput s q w,
      readOriginalKindInput s q w = some a ∧
        translate cat (interpretation s.current.environment.source.snapshot) (normalize a.written) = none := by
  have tape := positive_raw_projection_requires_full_original_kind_tape ok
  obtain ⟨source,key,args,read,written,checked⟩ := exact_original_kind_tape_readback tape
  obtain ⟨use,ps,_,mode,_⟩ := authentic_layout_reads_a_declared_use (check_tape_exact.mp checked).1
  have declared := use.sourced
  rw [mode] at declared
  refine ⟨source,read,?_⟩
  rw [written]
  exact genuinely_declared_mode_does_not_use_the_old_centered_application declared cat _

end Yulang.G21OriginalKind535
