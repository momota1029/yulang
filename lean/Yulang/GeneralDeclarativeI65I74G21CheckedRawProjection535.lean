import Yulang.GeneralDeclarativeI65I74G21RigidRawControls535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Request Origin)
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def projectMixedOperand (s : State) (l r : Origin) (parent : Nat) (args : List Pattern)
    (site : Site) : Option Expr :=
  match args[site.ordinal]? with
  | some (.var n) => some (.variable n)
  | some (.app leaf []) => do
    let scalar ← authoredBase s.current.environment leaf
    if checkScalarSite s.current.environment s.modes parent args.length l.endpoint r.endpoint
        site (.app leaf []) scalar then
      some (.primitive (.scalar scalar) [])
    else none
  | _ => none

/-- Positive raw projection, strictly limited to original variable and
authenticated primitive scalar children. It is a separate data-only
adapter, not a change to the old centered translator or resolver. -/
def projectOriginalMixedHead (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) : Option Expr :=
  match readOriginalKindInput s q w with
  | some a =>
    match a.written with
    | .app key children =>
      if checkTape s.current.environment s.modes key children.length
          a.left.endpoint a.right.endpoint tape then
        (tape.mapM (projectMixedOperand s a.left a.right key children)).map (.nominal key)
      else none
    | _ => none
  | none => none

theorem project_operand_preserves_written_variable_or_authorized_scalar
    {s l r parent args site exp} (ok : projectMixedOperand s l r parent args site = some exp) :
    (∃ n, args[site.ordinal]? = some (.var n) ∧ exp = .variable n) ∨
    (∃ leaf scalar, args[site.ordinal]? = some (.app leaf []) ∧ exp = .primitive (.scalar scalar) [] ∧
      checkScalarSite s.current.environment s.modes parent args.length l.endpoint r.endpoint
        site (.app leaf []) scalar = true) := by
  unfold projectMixedOperand at ok
  cases got : args[site.ordinal]? with
  | none => simp [got] at ok
  | some x =>
    cases x with
    | var n =>
      have eq : Expr.variable n = exp := by simpa [got] using ok
      exact .inl ⟨n,rfl,eq.symm⟩
    | app key xs =>
      cases xs with
      | cons => simp [got] at ok
      | nil =>
        cases source : authoredBase s.current.environment key with
        | none => simp [got,source] at ok
        | some scalar =>
          by_cases checked : checkScalarSite s.current.environment s.modes parent args.length
              l.endpoint r.endpoint site (.app key []) scalar = true
          · have eq : Expr.primitive (.scalar scalar) [] = exp := by
              simpa [got,source,checked] using ok
            exact .inr ⟨key,scalar,rfl,eq.symm,checked⟩
          · simp [got,source,checked] at ok
    | _ => simp [got] at ok

theorem positive_raw_projection_requires_full_original_kind_tape {s q w tape code}
    (ok : projectOriginalMixedHead s q w tape = some code) :
    checkOriginalKindTape s q w tape = true := by
  unfold projectOriginalMixedHead at ok
  cases input : readOriginalKindInput s q w with
  | none => simp [input] at ok
  | some a =>
    cases syntaxHead : a.written with
    | app key args =>
      by_cases done : checkTape s.current.environment s.modes key args.length
          a.left.endpoint a.right.endpoint tape = true
      · simpa only [checkOriginalKindTape,input,syntaxHead] using done
      · simp [input,syntaxHead,done] at ok
    | _ => simp [input,syntaxHead] at ok

namespace Actual
theorem actual_raw_projection_is_recovered_from_original_mixed_head535 :
    projectOriginalMixedHead rawProjectionState q ok Fixture.complete = some projected := rfl

theorem wrong_original_child_cannot_claim_the_same_raw_projection535 :
    projectOriginalMixedHead rawProjectionState q second Fixture.complete = none ∧
      projectOriginalMixedHead rawProjectionState q ok Fixture.complete.reverse = none :=
  ⟨rfl,rfl⟩
end Actual

end Yulang.G21OriginalKind535
