import Yulang.I145SurfaceCheckC697
import Yulang.CommonEffectTypeNormalisation

/-! Eliminate all recorded upper bounds of one fresh value. This is a
schematisation step, not choosing one type: the parameter remains arbitrary.
Bounds must reference only untouched slots. Mutual subtyping matters
because meeting with a bound need not be syntactic equality. -/
namespace Yulang.I145.C697.Clamp

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)

def Le (a b : Computation) := Comp.le Common.model a b
def VE (a b : Common.Ty) := Common.Subtype a b ∧ Common.Subtype b a

theorem le_equiv {a b c : Common.Ty} (h : VE a b) :
    Common.Subtype a c ↔ Common.Subtype b c :=
  ⟨Common.subtype_trans h.2,Common.subtype_trans h.1⟩

theorem upper_left (a b : Common.Ty) : Common.Subtype (.inter a b) a :=
  ((inter_upper_iff _ _ _).mp (Common.subtype_refl _)).1

theorem upper_right (a b : Common.Ty) : Common.Subtype (.inter a b) b :=
  ((inter_upper_iff _ _ _).mp (Common.subtype_refl _)).2

theorem clamp_fixed {a b : Common.Ty} (below : Common.Subtype a b) : VE (.inter a b) a :=
  ⟨upper_left a b,(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,below⟩⟩

theorem union_mono {a b c d : Common.Ty}
    (ha : Common.Subtype a c) (hb : Common.Subtype b d) :
    Common.Subtype (.union a b) (.union c d) :=
  Common.common_union_mono ha hb

theorem inter_mono {a b c d : Common.Ty}
    (ha : Common.Subtype a c) (hb : Common.Subtype b d) :
    Common.Subtype (.inter a b) (.inter c d) :=
  (inter_upper_iff _ _ _).mpr
    ⟨Common.subtype_trans (upper_left a b) ha,Common.subtype_trans (upper_right a b) hb⟩

theorem row_agrees (left right : α → Computation) (eq : ∀ i, (left i).2 = (right i).2)
    (row : RowTerm α) :
    row.eval Common.model left = row.eval Common.model right := by
  induction row <;> simp_all [RowTerm.eval]

theorem ty_equiv (left right : α → Computation)
    (eqRows : ∀ i, (left i).2 = (right i).2)
    (eqTy : ∀ i, VE (left i).1 (right i).1)
    (ty : TyTerm α) (visible : Existing ty) :
    VE (ty.eval Common.model left) (ty.eval Common.model right) := by
  induction visible with
  | var i => exact eqTy i
  | base | bottom | top | empty => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  | union _ _ x y => exact ⟨union_mono x.1 y.1,union_mono x.2 y.2⟩
  | inter _ _ x y => exact ⟨inter_mono x.1 y.1,inter_mono x.2 y.2⟩
  | pair _ _ x y =>
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨x.1,y.1⟩,
      (Common.common_pair_iff _ _ _ _).mpr ⟨x.2,y.2⟩⟩
  | record tag _ _ x y => exact ⟨Common.common_record_mono tag x.1 y.1,
      Common.common_record_mono tag x.2 y.2⟩
  | variant tag _ x => exact ⟨(Common.common_variant_iff tag _ _).mpr x.1,
      (Common.common_variant_iff tag _ _).mpr x.2⟩
  | arrow i o _ _ x y =>
    simp only [TyTerm.eval]
    rw [row_agrees left right eqRows i,row_agrees left right eqRows o]
    exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨x.2,Common.rowLe_refl _,y.1,Common.rowLe_refl _⟩,
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨x.1,Common.rowLe_refl _,y.2,Common.rowLe_refl _⟩⟩

theorem code_equiv (left right : α → Computation)
    (eqRows : ∀ i, (left i).2 = (right i).2)
    (eqTy : ∀ i, VE (left i).1 (right i).1)
    (code : CompTerm α) (visible : Existing code.ty) :
    Le (code.eval Common.model left) (code.eval Common.model right) ∧
      Le (code.eval Common.model right) (code.eval Common.model left) := by
  have types := ty_equiv left right eqRows eqTy code.ty visible
  have rows := row_agrees left right eqRows code.row
  have fwd : Common.rowLe (code.row.eval Common.model left) (code.row.eval Common.model right) :=
    fun i h => rows ▸ h
  have back : Common.rowLe (code.row.eval Common.model right) (code.row.eval Common.model left) :=
    fun i h => rows.symm ▸ h
  exact ⟨⟨types.1,fwd⟩,⟨types.2,back⟩⟩

def foldUpper : List (TyTerm α) → TyTerm α
  | [] => .top
  | [a] => a
  | a :: b :: rest => .inter a (foldUpper (b :: rest))

theorem foldUpper_exact (bounds : List (TyTerm α)) (ρ : α → Computation) (a : Common.Ty) :
    Common.Subtype a ((foldUpper bounds).eval Common.model ρ) ↔
      ∀ b ∈ bounds, Common.Subtype a (b.eval Common.model ρ) := by
  fun_induction foldUpper
  · exact ⟨fun _ _ h => (by cases h),fun _ => subtype_top _⟩
  · simp
  · rename_i l m tl ih
    change Common.Subtype a (.inter _ _) ↔ _
    exact (inter_upper_iff a _ _).trans ((and_congr_right fun _ => ih).trans
      (by simp only [List.forall_mem_cons]))

def substitution (bounds : List (TyTerm α)) : Option α → CompTerm (Option α)
  | some i => .var (some i)
  | none => ⟨.inter (.var none) ((foldUpper bounds).rename some),.var none⟩

def emit (bounds : List (TyTerm α)) (code : CompTerm (Option α)) : CompTerm (Option α) :=
  cleanCode (code.subst (substitution bounds))

def clipped (bounds : List (TyTerm α)) (ρ : α → Computation) (c : Computation) : Computation :=
  (.inter c.1 ((foldUpper bounds).eval Common.model ρ),c.2)

theorem emit_eval (bounds : List (TyTerm α)) (code : CompTerm (Option α))
    (ρ : α → Computation) (c : Computation) :
    (emit bounds code).eval Common.model (extend ρ c) =
      code.eval Common.model (extend ρ (clipped bounds ρ c)) := by
  rw [emit,cleanCode_eval,CompTerm.eval_subst]
  congr 1
  funext i
  cases i with
  | some i => rfl
  | none =>
    simp only [substitution,CompTerm.eval,TyTerm.eval,TyTerm.eval_rename,
      extend_none,extend_comp_some,RowTerm.eval,clipped]
    rfl

theorem unrestricted_parameter (bounds : List (TyTerm α)) (code : CompTerm (Option α))
    (visible : Existing code.ty) (ρ : α → Computation) (out : Computation) :
    (∃ arg : Computation, (∀ b ∈ bounds, Common.Subtype arg.1 (b.eval Common.model ρ)) ∧
      Le (code.eval Common.model (extend ρ arg)) out) ↔
    (∃ free : Computation, Le ((emit bounds code).eval Common.model (extend ρ free)) out) := by
  constructor
  · rintro ⟨arg,fit,wide⟩
    refine ⟨arg,?_⟩
    rw [emit_eval]
    have fixed := clamp_fixed ((foldUpper_exact bounds ρ arg.1).mpr fit)
    have congruence := code_equiv (extend ρ (clipped bounds ρ arg)) (extend ρ arg)
      (fun i => by cases i <;> rfl)
      (fun i => by cases i; exact fixed; exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩)
      code visible
    exact Yulang.I144.C690.FamilySemantics.le_trans _ _ _ congruence.1 wide
  · rintro ⟨free,wide⟩
    rw [emit_eval] at wide
    exact ⟨clipped bounds ρ free,(foldUpper_exact bounds ρ _).mp (upper_right _ _),wide⟩

end Yulang.I145.C697.Clamp
