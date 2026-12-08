import Yulang.I145CloseCheckedLedgerC697

/-! A checked public view cannot carry a numerically out-of-cut slot as
an invisible fixed semantic value. Only source family centres, rigid
named operation occurrences, and genuinely generalized local slots
survive here. -/
namespace Yulang.I145.C697.Emitter.FiniteAdapter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Rows (Test)
open Heads

def visibleName : Heads.Names (Rigid n) cut → Bool
  | .parameter (.inl (.stray _)) => false
  | _ => true

def visible (d : Ready n) : Bool := d.order.all visibleName

def checkedPreview (table : Table n) (ast : Yulang.I141.C675.Resolved s) :
    Option {d : Ready n // visible d = true} := do
  let rd ← preview table ast
  if h : visible rd = true then some ⟨rd,h⟩ else none

theorem no_hidden_capture (z : Ready n) (v : visible z = true)
    (arity : Nat) (fixed changedCap : Rigid n → Computation)
    (agreement : ∀ i, fixed (.center i) = changedCap (.center i))
    (free : Fin z.cutoff → Computation) :
    signal z.order (Named.decode arity (Sum.elim fixed free)) =
    signal z.order (Named.decode arity (Sum.elim changedCap free)) := by
  funext q
  cases scan : z.order[q]? with
  | none => simp [signal,scan]
  | some atom =>
    have solved := List.all_eq_true.mp v atom (List.mem_of_getElem? scan)
    simp only [signal,scan]
    cases atom with
    | operation _ => rfl
    | parameter x =>
      cases x with
      | inr _ => rfl
      | inl c =>
        cases c with
        | center i => exact agreement i
        | stray _ => cases solved

theorem checked_code_captures_only_named_centers (z : {d : Ready n // visible d = true})
    (arity : Nat) (fixed changedCap : Rigid n → Computation)
    (agreement : ∀ i, fixed (.center i) = changedCap (.center i))
    (free : Fin z.val.cutoff → Computation) (out : Computation) :
    z.val.Up arity fixed free out ↔ z.val.Up arity changedCap free out := by
  unfold Ready.Up
  rw [no_hidden_capture z.val z.property arity fixed changedCap agreement free]

theorem complete_checked_ledger (table : Table n) (ast : Yulang.I141.C675.Resolved s)
    (z : {d : Ready n // visible d = true}) (ran : checkedPreview table ast = some z)
    (cap : Rigid n → Computation) (out : Computation) :
    ∃ actual : RawRead n, run table ast = some actual ∧
      ((∃ f : Fin z.val.cutoff → Computation, z.val.Up s cap f out) ↔
        ∃ locals : Fin actual.limit → Computation,
          AllNeeds (semantics s actual.limit cap locals) actual.before.needs ∧
          Comp.le Common.model
            (actual.before.code.eval Common.model (semantics s actual.limit cap locals)) out) := by
  unfold checkedPreview preview at ran
  cases r : run table ast with
  | none => simp [r] at ran
  | some actual =>
    cases e : finalize actual with
    | none => simp [r,e] at ran
    | some selected =>
      change ((run table ast).bind finalize).bind (fun d =>
        if h : visible d = true then some ⟨d,h⟩ else none) = some z at ran
      simp only [r,Option.bind_some,e] at ran
      split at ran
      · obtain rfl := Option.some.inj ran.symm
        exact ⟨actual,rfl,(checked_exact_visited actual selected e s cap out).trans
          (run_retains_visited_models table ast actual r cap out).symm⟩
      · cases ran

#guard (checkedPreview Yulang.I144.C690.Controls.send.table Yulang.I144.C690.Controls.send.ast).isSome
#guard (checkedPreview Yulang.I144.C692.PolyControls.escapingInput.table
  Yulang.I144.C692.PolyControls.escapingInput.ast).isSome
#guard (checkedPreview Yulang.I144.C693.Structural.RecordGap.raw.table
  Yulang.I144.C693.Structural.RecordGap.raw.ast).isSome

end Yulang.I145.C697.Emitter.FiniteAdapter
