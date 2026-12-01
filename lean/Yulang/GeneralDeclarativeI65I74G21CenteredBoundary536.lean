import Yulang.GeneralDeclarativeI65I74G21AllRawSlots535
import Yulang.GeneralDeclarativeI65I74AuthoredInspectQuery456

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralDeclarationPatterns (Pattern normalize normalizeArgs)
open GeneralDeclarativeWitnessConstructorModes357 (SourceMode)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralNominalCenteredHeadMatExpressions (Expr application)
open GeneralDeclarativeI65.I72.AuthoredInspectQuery456

private theorem normalized_arguments_keep_arity536 (args : List Pattern) :
    (normalizeArgs args).length = args.length := by
  induction args with
  | nil => rfl
  | cons p ps ih => exact congrArg Nat.succ ih

private theorem compiled_arguments_keep_arity536 {s : State} {args : List Pattern} {out : List Expr}
    (run : compileQueries s args = some out) : out.length = args.length := by
  induction args generalizing out with
  | nil =>
    cases Option.some.inj run
    rfl
  | cons hd tl ih =>
    change ((compileQuery s hd).bind fun h =>
      (compileQueries s tl).bind fun t => some (h::t)) = some out at run
    obtain ⟨h,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨t,got,outEq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj outEq
    exact congrArg Nat.succ (ih got)

private theorem declared_source_excludes_legacy_application536 {s : State} {key ps}
    (head : SourceMode s.current.environment key (.declared ps)) (codes : List Expr) :
    legacyApply s key codes = none := by
  cases head with
  | declared _ noPrimitive noInvariant =>
    unfold legacyApply application
    cases (authoredRegistry s.current).constructors key <;>
      simp [interpretation,noPrimitive,noInvariant]

theorem nonunary_declared_source_cannot_use_existing_open_query_compiler536
    {s : State} {key : Nat} {ps} (head : SourceMode s.current.environment key (.declared ps))
    {args : List Pattern} (nonunary : args.length ≠ 1) :
    compileQuery s (normalize (.app key args)) = none := by
  change (compileQueries s (normalizeArgs args)).bind (compileApply s key) = none
  cases read : compileQueries s (normalizeArgs args) with
  | none => rfl
  | some codes =>
    have ln := (compiled_arguments_keep_arity536 read).trans (normalized_arguments_keep_arity536 args)
    have fail : codes.length ≠ 1 := fun h => nonunary (ln.symm.trans h)
    have noLegacy := declared_source_excludes_legacy_application536 head codes
    cases codes with
    | nil => simp [compileApply,noLegacy]
    | cons first rest =>
      cases rest with
      | nil => exact False.elim (fail rfl)
      | cons second rest => simp [compileApply,noLegacy]

/-- C456 is richer than the centered translator: it separately handles a
unary declared point. A successful authored nonunary projection still does
not have an old query at that source slot. -/
theorem positive_nonunary_projection_has_no_original_open_compiler_read536
    {s : State} {q : Request} {w tape out} (ok : projectOriginalMixedHead s q w tape = some out)
    (nonunary : tape.length ≠ 1) :
    ∃ a : OriginalKindInput s q w, readOriginalKindInput s q w = some a ∧
      compileQuery s (normalize a.written) = none := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly ok
  obtain ⟨use,ps,_,mode,_⟩ := authentic_layout_reads_a_declared_use (check_tape_exact.mp a.kindCheck).1
  have declared := use.sourced
  rw [mode] at declared
  refine ⟨a.input,a.readback,?_⟩
  rw [a.written]
  exact nonunary_declared_source_cannot_use_existing_open_query_compiler536 declared
    (fun h => nonunary ((checked_tape_has_exact_length a.kindCheck).trans h))

end Yulang.G21OriginalKind535
