import Yulang.I145FiniteLedgerAdapterC697

/-! When every leftover condition follows by a verified local check, the
actual visited finite ledger can expose one checked existing code. A
failed check keeps it in the internal path. The theorem is exact for
that visited ledger, not (yet) a theorem that the source generates it. -/
namespace Yulang.I145.C697.Emitter.FiniteAdapter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Rows (Test checks)
open Yulang.I145.C696.Readback (cleanCode traversalNames recover)

def obvious [DecidableEq α] : Test α → Bool
  | .value a b =>
    match a,b with
    | .bottom,_ | _,.top | .exactEmpty,.emptyRecord | .record _ _ _,.emptyRecord => true
    | _,_ => eqTy a b
  | .effect a b =>
    match a with
    | .empty => true
    | _ => eqRow a b

theorem obvious_valid [DecidableEq α] (val : α → Computation) (c : Test α)
    (ok : obvious c = true) : c.Holds val := by
  cases c with
  | effect a b =>
    simp only [obvious] at ok
    split at ok
    · exact Common.rowEmpty_le _
    · obtain rfl := eqRow_sound _ _ ok
      exact Common.rowLe_refl _
  | value a b =>
    simp only [obvious] at ok
    split at ok
    · exact CommonEffectTypeNormalisation.bottom_subtype _
    · exact CommonEffectTypeNormalisation.subtype_top _
    · exact Common.exactEmpty_below_width
    · exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl
    · obtain rfl := eqTy_sound _ _ ok
      exact Common.subtype_refl _

structure Ready (n : Nat) where
  cutoff : Nat
  display : Surface.Checked
  order : List (Heads.Names (Rigid n) cutoff)

def signal (names : List α) (val : α → Computation) (j : Nat) : Computation :=
  match names[j]? with
  | some k => val k
  | none => (Common.model.bottom,Common.model.empty)

def Ready.Up (z : Ready n) (arity : Nat) (cap : Rigid n → Computation)
    (free : Fin z.cutoff → Computation) (out : Computation) : Prop :=
  Comp.le Common.model (z.display.code.eval Common.model
    (signal z.order (Named.decode arity (Sum.elim cap free)))) out

theorem name_code_eval [BEq α] [LawfulBEq α] (code : CompTerm α) (d : Surface.Checked)
    (decoded : Surface.checked code = some d) (val : α → Computation) :
    d.code.eval Common.model (signal (traversalNames (cleanCode code)) val) = code.eval Common.model val := by
  have eq : signal (traversalNames (cleanCode code)) val = recover (cleanCode code) val := by
    funext k
    unfold signal recover
    rfl
  exact (congrArg (fun ρ => d.code.eval Common.model ρ) eq).trans (Surface.returned_eval _ _ decoded val)

def finalize (result : RawRead n) : Option (Ready n) := do
  if result.after.needs.all obvious then
    let normalized ← Surface.checked result.after.body
    return ⟨result.limit,normalized,traversalNames (cleanCode result.after.body)⟩
  else none

theorem checked_exact_visited (result : RawRead n) (emitted : Ready n) (okay : finalize result = some emitted)
    (arity : Nat) (cap : Rigid n → Computation) (out : Computation) :
    (∃ free : Fin emitted.cutoff → Computation, emitted.Up arity cap free out) ↔
    ∃ free : Fin result.limit → Computation, result.after.Up (Named.decode arity (Sum.elim cap free)) out := by
  unfold finalize at okay
  split at okay
  · rename_i resolved
    cases seen : Surface.checked result.after.body with
    | none => simp [seen] at okay
    | some display =>
      simp only [seen] at okay
      obtain rfl := Option.some.inj okay.symm
      constructor
      · rintro ⟨free,proof⟩
        have eq := name_code_eval result.after.body display seen (Named.decode arity (Sum.elim cap free))
        unfold Ready.Up at proof
        exact ⟨free,fun g mem => obvious_valid _ g (List.all_eq_true.mp resolved g mem),eq ▸ proof⟩
      · rintro ⟨free,_,proof⟩
        have eq := name_code_eval result.after.body display seen (Named.decode arity (Sum.elim cap free))
        refine ⟨free,?_⟩
        unfold Ready.Up
        exact eq.symm ▸ proof
  · cases okay

def preview (table : Table n) (ast : Yulang.I141.C675.Resolved s) : Option (Ready n) :=
  (run table ast).bind finalize

#guard (preview Yulang.I144.C690.Controls.send.table Yulang.I144.C690.Controls.send.ast).isSome
#guard (preview Yulang.I144.C692.PolyControls.escapingInput.table
  Yulang.I144.C692.PolyControls.escapingInput.ast).isSome
#guard (preview Yulang.I144.C693.Structural.RecordGap.raw.table
  Yulang.I144.C693.Structural.RecordGap.raw.ast).isSome
#guard (preview Tail.Actual.input.table Tail.Actual.input.ast).isNone

end Yulang.I145.C697.Emitter.FiniteAdapter
