import Yulang.I145EscapingSchemeC696

/-! One syntax-only normalization of the existing row and type code:
remove empty joins. This is not yet the full §7.4b renderer (naming,
lattice grouping, and ordering are separate obligations). -/
namespace Yulang.I145.C696.Readback
open Core.PresenceGeneration (RowTerm TyTerm Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144

def joinWithoutEmpty : RowTerm α → RowTerm α → RowTerm α
  | .empty,b => b
  | a,.empty => a
  | a,b => .join a b

theorem joinWithoutEmpty_eval (a b : RowTerm α) (assign : α → Computation) :
    (joinWithoutEmpty a b).eval Common.model assign =
      Common.rowJoin (a.eval Common.model assign) (b.eval Common.model assign) := by
  cases a <;> cases b <;> funext j <;> apply propext <;>
    simp [joinWithoutEmpty,RowTerm.eval,Common.model,Common.rowJoin,Common.rowEmpty]

def cleanRow : RowTerm α → RowTerm α
  | .join a b => joinWithoutEmpty (cleanRow a) (cleanRow b)
  | x => x

theorem cleanRow_eval (r : RowTerm α) (assign : α → Computation) :
    (cleanRow r).eval Common.model assign = r.eval Common.model assign := by
  induction r with
  | var _ | empty => rfl
  | join a b ha hb => simp only [cleanRow,joinWithoutEmpty_eval,ha,hb]; rfl

def cleanTy : TyTerm α → TyTerm α
  | .union a b => .union (cleanTy a) (cleanTy b)
  | .inter a b => .inter (cleanTy a) (cleanTy b)
  | .pair a b => .pair (cleanTy a) (cleanTy b)
  | .required l a => .required l (cleanTy a)
  | .recordDefault l a b => .recordDefault l (cleanTy a) (cleanTy b)
  | .record l a b => .record l (cleanTy a) (cleanTy b)
  | .variant l a => .variant l (cleanTy a)
  | .arrow a ar b br => .arrow (cleanTy a) (cleanRow ar) (cleanTy b) (cleanRow br)
  | t => t

theorem cleanTy_eval (t : TyTerm α) (assign : α → Computation) :
    (cleanTy t).eval Common.model assign = t.eval Common.model assign := by
  induction t <;> simp_all only [cleanTy,TyTerm.eval,cleanRow_eval]

def cleanCode (c : CompTerm α) : CompTerm α := ⟨cleanTy c.ty,cleanRow c.row⟩

theorem cleanCode_eval (c : CompTerm α) (assign : α → Computation) :
    (cleanCode c).eval Common.model assign = c.eval Common.model assign :=
  Prod.ext (cleanTy_eval c.ty assign) (cleanRow_eval c.row assign)

theorem captured_record_uses_normal_code (v : Fin 1 → Common.Ty) (out : Computation) :
    C690.Interface.Typed C693.Structural.RecordGap.program v out ↔
      Comp.le Common.model ((cleanCode RecordGap.witnessCode).eval Common.model (RecordGap.slots v)) out := by
  rw [cleanCode_eval]
  exact RecordGap.normal_type_principal_in_models v out

theorem escaped_identity_uses_normal_code (v : Fin 1 → Common.Ty) (out : Computation) :
    C690.Interface.Typed C692.PolyControls.escaping v out ↔
      ∃ a, Comp.le Common.model ((cleanCode Escaping.witnessCode).eval Common.model (Escaping.slots v a)) out := by
  simp only [cleanCode_eval]
  exact Escaping.escaped_id_principal_in_models v out

end Yulang.I145.C696.Readback
