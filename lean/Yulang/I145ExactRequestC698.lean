import Yulang.I145ExactBranchC698

/-! Requests retain the exact declared centre and rigid occurrence through
the independent typing rule. Zero local choices do not mean zero effects. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I144.C693.GenericFamily (semantics fromFamily Decl Centre)
open Yulang.I143.C688.SymbolicCenter
open Yulang.I143.C679.LetEta (comp_refl)

def familySignature (v : Fin n → Common.Ty) (d : Ref n) : SemanticSignature :=
  { locals := 0, input := fun _ => .base .unit, output := fun _ => v d.center, key := d.declaration, extra := [] }

theorem familySignature_lookup (table : Table n) (v : Fin n → Common.Ty) (op : Nat)
    (d : Ref n) (decl : table[op]? = some d) :
    (semantics (fromFamily table) v)[op]? = some (familySignature v d) := by
  simp only [semantics,fromFamily,List.getElem?_map,decl,Option.map_some]
  rfl

theorem request_at {table : Table n} {Γ : List (CommonEffectRecursiveSource.Binding 1)}
    {v : Fin n → Common.Ty} {slots : Nat → Computation} {a : Step n} {e : CommonEffectRecursiveSource.Expr 1}
    (op : Nat) (d : Ref n) (dAt : table[op]? = some d)
    (ha : ExactAt (semantics (fromFamily table) v) Γ e (decode v slots) a) :
    ExactAt (semantics (fromFamily table) v) Γ (.request op e) (decode v slots)
      ⟨⟨.var (centerName d.center),join a.code.row (.var (.operation d.declaration))⟩,
        a.needs ++ [.val a.code.ty (.base .unit)],none⟩ := by
  intro out
  let γ := decode v slots
  let r := a.code.row.eval Common.model γ
  let h := (CommonSignedRows.commonAlgebra 1).head d.declaration
  have atIndex := familySignature_lookup table v op d dAt
  change CommonEffectRecursiveSource.Typing (semantics (fromFamily table) v) Γ (.request op e) out ↔
    AllNeeds γ (a.needs ++ [.val a.code.ty (.base .unit)]) ∧
    Comp.le Common.model (v d.center,(join a.code.row (.var (.operation d.declaration))).eval Common.model γ) out
  rw [oneAppended,eval_join,CommonEffectRecursiveSource.Typing.request_iff]
  change _ ↔ (AllNeeds γ a.needs ∧ Need.Holds γ (.val a.code.ty (.base .unit))) ∧
     Comp.le Common.model (v d.center,Common.rowJoin r h) out
  constructor
  · rintro ⟨signature,found,l,row,typed,val,eff⟩
    obtain rfl := Option.some.inj (found.symm.trans atIndex)
    have ch := (ha _).mp typed
    have smaller := join_down ch.2.2 (show Common.rowLe h (Common.rowJoin h Common.rowEmpty) from
      fun j hm => .inl hm)
    exact ⟨⟨ch.1,ch.2.1⟩,val,fun j hm => eff j (smaller j hm)⟩
  · rintro ⟨⟨ok,fits⟩,upper⟩
    refine ⟨familySignature v d,atIndex,Fin.elim0,r,(ha _).mpr ⟨ok,fits,Common.rowLe_refl _⟩,upper.1,?_⟩
    intro j hm
    apply upper.2 j
    exact hm.elim Or.inl (fun both => both.elim Or.inr False.elim)

end Yulang.I145.C698.Relation
