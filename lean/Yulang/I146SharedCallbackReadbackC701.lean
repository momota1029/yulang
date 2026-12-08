import Yulang.I146SharedCallbackCloseC701

/-! The executed common-mask draft returns one checked existing type.
For every source centre valuation, its complete result set equals
ordinary declarative typing in both directions. -/
namespace Yulang.I146.C701.Callback

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Value)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I145.C697.Arrow (fnValue)
open Common (rowEmpty)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

def portValues (ρ : Port n → Computation) : Values := fun j => (ρ (.site j)).1

theorem value_names_read (p : Trace table key) (j : Nat) (ρ : Port n → Computation) :
    (p.node j).value.eval Common.model (decode 1 ρ) = p.value (portValues ρ) j := by
  induction p generalizing j with
  | leaf op ref look exact perm allowed b => rfl
  | pair l r il ir =>
    change Common.pair ((l.node j).value.eval Common.model (decode 1 ρ))
      ((r.node (j+l.count)).value.eval Common.model (decode 1 ρ)) = _
    rw [il,ir]
    rfl

theorem bound_read (key : Nat) (ρ : Port n → Computation) :
    (boundCode key).eval Common.model (decode 1 ρ) = headTail key (ρ .tail).2 :=
  extend_eval [_] tailPort 1 ρ

theorem requirement_read (key : Nat) (j : Nat) (ρ : Port n → Computation) :
    (required key j).eval Common.model (decode 1 ρ) = callTy (portValues ρ j) (headTail key (ρ .tail).2) := by
  change Comp.arrow Common.model unitInput
    (portValues ρ j,(boundCode key).eval Common.model (decode 1 ρ)) = _
  rw [bound_read]
  rfl

theorem meet_fold_reads (key : Nat) (ρ : Port n → Computation) (js : List Nat) (init : Value n) :
    (js.foldl (fun cur i => .inter cur (required key i)) init).eval Common.model (decode 1 ρ) =
      meetRest (init.eval Common.model (decode 1 ρ))
        (js.map (fun j => callTy (portValues ρ j) (headTail key (ρ .tail).2))) := by
  induction js generalizing init with
  | nil => rfl
  | cons j rest ih =>
    change (rest.foldl (fun (cur : Value n) i => .inter cur (required key i)) (.inter init (required key j))).eval Common.model (decode 1 ρ) =
      meetRest (.inter (init.eval Common.model (decode 1 ρ))
        (callTy (portValues ρ j) (headTail key (ρ .tail).2))) _
    rw [ih]
    change meetRest (.inter (init.eval Common.model (decode 1 ρ))
      ((required key j).eval Common.model (decode 1 ρ))) _ = _
    rw [requirement_read]

theorem meet_code_reads (key : Nat) (ρ : Port n → Computation) (js : List Nat) :
    (codeMeet key js).eval Common.model (decode 1 ρ) =
      meet (js.map (fun j => callTy (portValues ρ j) (headTail key (ρ .tail).2))) := by
  cases js with
  | nil => rfl
  | cons j rest =>
    simp only [codeMeet, List.map_cons,meet,meet_fold_reads,requirement_read] <;> rfl

theorem code_is_the_saturation (p : Trace table key) (ρ : Port n → Computation) :
    (p.publicCode (n := n)).eval Common.model (decode 1 ρ) = saturation p (portValues ρ) 0 (ρ .tail).2 := by
  change fnValue (((codeMeet key (List.range' 0 p.count)).eval Common.model (decode 1 ρ)),
      (boundCode key).eval Common.model (decode 1 ρ))
    (((p.node 0).value.eval Common.model (decode 1 ρ)),(ρ .tail).2) rowEmpty = _
  rw [meet_code_reads,bound_read,value_names_read]
  rfl

def VisibleOnly (key : Nat) (names : List (Name α)) : Prop := ∀ k, .visible k ∈ names → k = key

theorem visible_append {a b : List (Name α)} (l : VisibleOnly key a) (r : VisibleOnly key b) :
    VisibleOnly key (a++b) := fun k mem => (List.mem_append.mp mem).elim (l k) (r k)

theorem tail_only (key : Nat) : VisibleOnly key (rowSlots (tailPort (n := n))) := by
  intro k h
  cases List.mem_singleton.mp h

theorem bound_only (key : Nat) : VisibleOnly key (rowSlots (boundCode (n := n) key)) := by
  intro k h
  change Name.visible k ∈ ([.visible key] ++ [.param .tail] : List (Name (Port n))) at h
  rcases List.mem_append.mp h with left|right
  · exact Name.visible.inj (List.mem_singleton.mp left)
  · cases List.mem_singleton.mp right

theorem result_syntax (p : Trace table key) (j : Nat) :
    Existing (p.node (n := n) j).value ∧ VisibleOnly key (typeSlots (p.node (n := n) j).value) := by
  induction p generalizing j with
  | leaf op ref look exact perm allowed b =>
    refine ⟨.union (.var _) (.base _),?_⟩
    intro k h
    cases List.mem_singleton.mp h
  | pair l r il ir => exact ⟨.pair (il j).1 (ir (j+l.count)).1,
      visible_append (il j).2 (ir (j+l.count)).2⟩

theorem required_syntax (key j : Nat) :
    Existing (required (n := n) key j) ∧ VisibleOnly key (typeSlots (required (n := n) key j)) :=
  ⟨.arrow _ _ (.base _) (.var _),visible_append (fun _ h => by cases List.mem_singleton.mp h) (bound_only key)⟩

theorem meet_syntax (key : Nat) (js : List Nat) :
    Existing (codeMeet (n := n) key js) ∧ VisibleOnly key (typeSlots (codeMeet (n := n) key js)) := by
  have fold (xs : List Nat) (init : Value n)
      (good : Existing init ∧ VisibleOnly key (typeSlots init)) :
      let x := xs.foldl (fun old j => .inter old (required key j)) init
      Existing x ∧ VisibleOnly key (typeSlots x) := by
    induction xs generalizing init with
    | nil => exact good
    | cons a as ih =>
      have primary := required_syntax (n := n) key a
      exact ih (.inter init (required key a)) ⟨.inter good.1 primary.1,visible_append good.2 primary.2⟩
  cases js with
  | nil => exact ⟨.top,fun _ h => by cases h⟩
  | cons j tail => exact fold tail _ (required_syntax key j)

theorem trace_readback_total (p : Trace table key) :
    ∃ r : Readback (Port n), checked p.draft.allowed p.draft.code = some r := by
  have domain := meet_syntax (n := n) key (List.range' 0 p.count)
  have range := result_syntax (n := n) p 0
  have ty : Existing (p.publicCode (n := n)).ty := .arrow _ _ domain.1 range.1
  have names : VisibleOnly key (codeSlots (p.publicCode (n := n))) :=
    visible_append (visible_append (visible_append (visible_append domain.2
      (bound_only key)) range.2) (tail_only key)) (fun _ h => by cases h)
  refine checked_total_given_surface _ _ ty ?_
  intro k mem
  have same := names k mem
  subst k
  change key ∈ List.replicate p.count key
  exact List.mem_replicate.mpr ⟨Nat.ne_of_gt (count_positive p),rfl⟩

def assembleValuation (v : Fin n → Common.Ty) (vals : Values) (tail : Common.Row) : Port n → Computation :=
  putCenters v fun
    | .site j => (vals j,rowEmpty)
    | .tail => (.bottom,tail)
    | _ => (.bottom,rowEmpty)

theorem any_callback_trace_is_an_actual_checked_scheme (p : Trace table key) : FamilyExact p.input := by
  obtain ⟨r,checkedHere⟩ := trace_readback_total p
  have got := (checked_contract _ _ _ checkedHere).2.2
  refine ⟨r,?_,fun v out => (shared_tail_covers_all_results p v 0 out).trans ?_⟩
  · change (Yulang.I146.C698.Shared.Assembly.selectedDraft table p.input.ast).bind
      (fun d => checked d.allowed d.code) = some r
    rw [actual_dispatch_is_port_branch,port_compiles_trace]
    exact checkedHere
  · constructor
    · rintro ⟨vals,tail,above⟩
      let ρ := assembleValuation v vals tail
      refine ⟨ρ,centers_restored _ _,(got 1 ρ out).mpr ?_⟩
      change Comp.le Common.model ((p.publicCode (n := n)).eval Common.model (decode 1 ρ)) out
      rw [code_is_the_saturation]
      exact above
    · rintro ⟨ρ,_,up⟩
      have found : Comp.le Common.model ((p.publicCode (n := n)).eval Common.model (decode 1 ρ)) out :=
        (got 1 ρ out).mp up
      rw [code_is_the_saturation] at found
      exact ⟨portValues ρ,(ρ .tail).2,found⟩

end Yulang.I146.C701.Callback
