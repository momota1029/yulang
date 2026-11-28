import Yulang.GeneralDeclarativeI65I74LiteralWhereReadiness494
import Yulang.GeneralDeclarativeI65I74RepeatedCentersSource421

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (byMode Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds)
open GeneralNominalMaterialization (Mode)
open Checker408 (Problem)
open RepeatedCenters421 (checkRange exact_range_bounds421)

/-- A receipt names three *already retained* source coordinates. It does
not choose a model or allocate a center when none is written. -/
structure RawWhereSpan494 where
  root : Capture
  label : Nat
  field : Capture
  tail : Capture
  origins : Capture

def RawWhereSpan494.names (a : RawWhereSpan494) (mode : Mode) : RawTailNames493 :=
  ⟨byMode a.root mode,a.label,byMode a.field mode,byMode a.tail mode⟩

def RawWhereSpan494.atMode (p : Problem) (a : RawWhereSpan494) (mode : Mode) : Prop :=
  let v := a.names mode
  (∃ o : Origin, p.state.core.origins[byMode a.origins mode]? = some o ∧
    o.slot = v.root ∧ o.endpoint = openTerm v.label v.field v.tail) ∧
  openRow v.root v.label v.field v.tail ∈ p.state.core.current.ordinary.equations ∧
  intRow v.field ∈ p.state.core.current.ordinary.equations

def RawWhereSpan494.checkAt (p : Problem) (a : RawWhereSpan494) (mode : Mode) : Bool :=
  let v := a.names mode
  checkOriginalTailOrigin493 p (byMode a.origins mode) v &&
    (decide (openRow v.root v.label v.field v.tail ∈ p.state.core.current.ordinary.equations) &&
     decide (intRow v.field ∈ p.state.core.current.ordinary.equations))

theorem check_where_span_mode_exact494 (p : Problem) (a : RawWhereSpan494) (mode : Mode) :
    a.checkAt p mode = true ↔ a.atMode p mode := by
  simp only [RawWhereSpan494.checkAt,RawWhereSpan494.atMode,Bool.and_eq_true,
    decide_eq_true_eq,checkOriginalTailOrigin493_exact]

def originalWhereSpanArg494 (p : Problem) (root : Capture) : Bool :=
  match p.root.demand.arguments with
  | [arg] => decide (arg.lower = root.lower ∧ arg.center = root.center ∧ arg.upper = root.upper)
  | _ => false

theorem original_where_span_argument_exact494 (p : Problem) (root : Capture) :
    originalWhereSpanArg494 p root = true ↔ p.root.demand.arguments = [root] := by
  unfold originalWhereSpanArg494
  cases h : p.root.demand.arguments with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => cases a; cases root; simp [Capture.mk.injEq]
    | cons c rest => simp

def OriginalRawWhereSpan494 (p : Problem) (a : RawWhereSpan494) : Prop :=
  p.root.demand.arguments = [a.root] ∧ p.root.demand.outputs = [] ∧
  checkRange p.state a.root ∧ checkRange p.state a.tail ∧
  ∀ mode, a.atMode p mode

def checkOriginalRawWhereSpan494 (p : Problem) (a : RawWhereSpan494) : Bool :=
  originalWhereSpanArg494 p a.root &&
    (p.root.demand.outputs.isEmpty &&
     (decide (checkRange p.state a.root) && (decide (checkRange p.state a.tail) &&
      (a.checkAt p .lower && (a.checkAt p .actual && a.checkAt p .upper)))))

theorem check_original_raw_where_span_exact494 (p : Problem) (a : RawWhereSpan494) :
    checkOriginalRawWhereSpan494 p a = true ↔ OriginalRawWhereSpan494 p a := by
  simp only [checkOriginalRawWhereSpan494,OriginalRawWhereSpan494,Bool.and_eq_true,
    original_where_span_argument_exact494,List.isEmpty_iff,decide_eq_true_eq,
    check_where_span_mode_exact494]
  constructor
  · rintro ⟨arg,out,root,tail,l,m,u⟩
    exact ⟨arg,out,root,tail,fun mode => by cases mode with | lower => exact l | upper => exact u | actual => exact m⟩
  · rintro ⟨arg,out,root,tail,all⟩
    exact ⟨arg,out,root,tail,all .lower,all .actual,all .upper⟩

theorem checked_original_raw_where_span_bounds494 {p : Problem} {a : RawWhereSpan494}
    (checked : checkOriginalRawWhereSpan494 p a = true) :
    Bounds p.state.core.current.ordinary a.root ∧ Bounds p.state.core.current.ordinary a.tail := by
  obtain ⟨_,_,r,t,_⟩ := (check_original_raw_where_span_exact494 p a).mp checked
  exact ⟨exact_range_bounds421 r,exact_range_bounds421 t⟩

theorem one_original_where_span_mode_cannot_relabel_tail494 {p : Problem}
    {a b : RawWhereSpan494} {mode : Mode} (left : a.atMode p mode) (right : b.atMode p mode)
    (sameOrigin : byMode a.origins mode = byMode b.origins mode) :
    a.names mode = b.names mode := by
  obtain ⟨⟨o,ll,ls,le⟩,_,_⟩ := left
  obtain ⟨⟨v,rl,rs,re⟩,_,_⟩ := right
  rw [sameOrigin] at ll
  obtain rfl := Option.some.inj (ll.symm.trans rl)
  have eq := le.symm.trans re
  have l : a.label = b.label := by
    simpa [RawWhereSpan494.names,openTerm] using congrArg (fun x => match x with
    | .ordinary (.record n _ _) => n | _ => 0) eq
  have f : byMode a.field mode = byMode b.field mode := by
    simpa [RawWhereSpan494.names,openTerm] using congrArg (fun x => match x with
    | .ordinary (.record _ (.var n) _) => n | _ => 0) eq
  have t : byMode a.tail mode = byMode b.tail mode := by
    simpa [RawWhereSpan494.names,openTerm] using congrArg (fun x => match x with
    | .ordinary (.record _ _ (.var n)) => n | _ => 0) eq
  have r : byMode a.root mode = byMode b.root mode := ls.symm.trans rs
  simp [RawWhereSpan494.names,r,l,f,t]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
