import Yulang.I144PolyControlsC692

/-! A partial literal-union comparison on actual Common types, not on a
string profile or a caller's guessed subtype predicate. Outside this
vocabulary it returns none. Other finite checks are independent. -/
namespace Yulang.I144.C692.Finite
open Common (Ty Row Subtype rowLe rowEmpty rowJoin)
open Yulang.I143.C689

structure Decision (P : Prop) where
  answer : Bool
  exact : answer = true ↔ P

def Decision.move (d : Decision P) (eqv : P ↔ Q) : Decision Q :=
  ⟨d.answer,d.exact.trans eqv⟩

def Decision.both (p : Decision P) (q : Decision Q) : Decision (P ∧ Q) :=
  ⟨p.answer && q.answer,Bool.and_eq_true_iff.trans (and_congr p.exact q.exact)⟩

def truth (P : Prop) (proved : P) : Decision P :=
  ⟨true,⟨fun _ => proved,fun _ => rfl⟩⟩

structure Scalar (type : Ty) where
  items : List Inference.Base
  exact : ∀ target, Subtype type target ↔ ∀ b ∈ items, Subtype (.base b) target

def scalar : (type : Ty) → Option (Scalar type)
  | .base b => some ⟨[b],fun _ => by simp⟩
  | .bottom => some ⟨[],fun _ => ⟨fun _ _ h => (List.not_mem_nil h).elim,
      fun _ => CommonEffectTypeNormalisation.bottom_subtype _⟩⟩
  | .union a b => do
    let left ← scalar a
    let right ← scalar b
    return ⟨left.items ++ right.items,fun target =>
      (Common.common_union_is_join _ _ _).trans <|
        (and_congr (left.exact target) (right.exact target)).trans ⟨by
          rintro ⟨l,r⟩ x mem
          exact (List.mem_append.mp mem).elim (l x) (r x),fun both =>
          ⟨fun x hx => both x (List.mem_append_left _ hx),
            fun x hx => both x (List.mem_append_right _ hx)⟩⟩⟩
  | _ => none

theorem Scalar.equivalent {type : Ty} (s : Scalar type) : Common.Equivalent type (BaseUnionOrder.ty s.items) :=
  ⟨(s.exact _).mpr ((BaseUnionOrder.source_union _ _).mp (Common.subtype_refl _)),
    (BaseUnionOrder.source_union _ _).mpr ((s.exact _).mp (Common.subtype_refl _))⟩

def checkType (a b : Ty) : Option (Decision (Subtype a b)) :=
  match a with
  | .bottom => some (truth _ (CommonEffectTypeNormalisation.bottom_subtype _))
  | other => do
    let x ← scalar other
    let y ← scalar b
    let check : Decision (∀ a ∈ x.items, a ∈ y.items) :=
      ⟨x.items.all (fun a => decide (a ∈ y.items)),by simp only [List.all_eq_true,decide_eq_true_eq]⟩
    let actual : Subtype (BaseUnionOrder.ty x.items) (BaseUnionOrder.ty y.items) ↔ Subtype other b :=
      ⟨fun h => Common.subtype_trans x.equivalent.1 (Common.subtype_trans h y.equivalent.2),
        fun h => Common.subtype_trans x.equivalent.2 (Common.subtype_trans h y.equivalent.1)⟩
    return check.move ((BaseUnionOrder.subset_iff _ _).symm.trans actual)

def Pure (r : Row) : Prop := rowLe r rowEmpty

def pureEmpty : Decision (Pure rowEmpty) := truth _ (Common.rowEmpty_le _)

def pureJoin (a b : Row) (left : Decision (Pure a)) (right : Decision (Pure b)) :
    Decision (Pure (rowJoin a b)) :=
  (left.both right).move ⟨fun ⟨l,r⟩ p h => h.elim (l p) (r p),
    fun h => ⟨fun p ev => h p (.inl ev),fun p ev => h p (.inr ev)⟩⟩

def pureTestJoin (a b : Row) (left : Option (Decision (Pure a))) (right : Option (Decision (Pure b))) :
    Option (Decision (Pure (rowJoin a b))) := do return pureJoin a b (← left) (← right)

def pureHead (key : Nat) : Decision (Pure (Yulang.I143.C680.FreeAxisFamily.row key)) :=
  ⟨false,⟨(fun h => nomatch h),fun h => False.elim (h (key,[0]) ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩)⟩⟩

def width (t : Ty) : Decision (Subtype t Common.emptyRecord) :=
  ⟨CommonDefaultRequired.recordShape t,(CommonRecordTargetProfiles.subtype_emptyRecord_iff _).symm⟩

def available (l : Nat) (t : Ty) : Decision (∃ p, CommonPayloadProjection.fieldType [] l t = some p) :=
  ⟨(CommonPayloadProjection.fieldType [] l t).isSome,C691.ComposedGate.projected_test l t⟩

end Yulang.I144.C692.Finite
