import Yulang.I146ProductCaptureReadbackC700

/-! A sufficient, independently checked structural inclusion test for
known scalar application domains. Row denotations can be arbitrary;
row inclusion here relies only on inclusion of literal atom names. -/
namespace Yulang.I146.C700.Subtype

open Core.PresenceGeneration (Comp TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Emitter (eqTy eqTy_sound)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype subtype_top inter_upper_iff)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Yulang.I145.C697.Arrow (fnValue arrow_le)

def atoms : RowTerm α → List α
  | .empty => []
  | .var a => [a]
  | .join a b => atoms a ++ atoms b

theorem row_atoms (row : RowTerm α) (ρ : α → Computation) (point : Common.Occurrence) :
    row.eval Common.model ρ point ↔ ∃ name ∈ atoms row, (ρ name).2 point := by
  induction row with
  | empty =>
    exact ⟨False.elim,fun ⟨_,h,_⟩ => by cases h⟩
  | var a =>
    exact ⟨fun h => ⟨a,List.mem_cons_self,h⟩,
      fun ⟨name,which,h⟩ => List.mem_singleton.mp which ▸ h⟩
  | join a b ha hb =>
    change a.eval Common.model ρ point ∨ b.eval Common.model ρ point ↔ _
    constructor
    · rintro (h|h)
      · obtain ⟨x,m,r⟩ := ha.mp h
        exact ⟨x,List.mem_append_left _ m,r⟩
      · obtain ⟨x,m,r⟩ := hb.mp h
        exact ⟨x,List.mem_append_right _ m,r⟩
    · rintro ⟨x,m,r⟩
      exact (List.mem_append.mp m).elim
        (fun h => .inl (ha.mpr ⟨x,h,r⟩)) (fun h => .inr (hb.mpr ⟨x,h,r⟩))

def rowLE [DecidableEq α] (a b : RowTerm α) : Bool :=
  (atoms a).all ((atoms b).contains ·)

theorem rowLE_sound [DecidableEq α] (a b : RowTerm α) (ρ : α → Computation)
    (h : rowLE a b = true) : Common.rowLe (a.eval Common.model ρ) (b.eval Common.model ρ) := by
  intro point present
  obtain ⟨name,mem,p⟩ := (row_atoms a ρ point).mp present
  exact (row_atoms b ρ point).mpr ⟨name,List.contains_iff_mem.mp ((List.all_eq_true.mp h) name mem),p⟩

def query [DecidableEq α] : Nat → TyTerm α → TyTerm α → Bool
  | 0,_,_ => false
  | k+1,a,b =>
    if eqTy a b then true else
    match a,b with
    | .bottom,_ | _,.top | .exactEmpty,.emptyRecord | .record _ _ _,.emptyRecord => true
    | .union x y,z => query k x z && query k y z
    | x,.inter y z => query k x y && query k x z
    | x,.union y z => query k x y || query k x z
    | .inter x y,z => query k x z || query k y z
    | .pair x y,.pair z w => query k x z && query k y w
    | .variant a x,.variant b y => (a == b) && query k x y
    | .arrow a r b s,.arrow c u d v =>
      ((query k c a && rowLE u r) && query k b d) && rowLE s v
    | _,_ => false

theorem query_sound [DecidableEq α] (fuel : Nat) (a b : TyTerm α)
    (ρ : α → Computation) (ok : query fuel a b = true) :
    Common.Subtype (a.eval Common.model ρ) (b.eval Common.model ρ) := by
  induction fuel generalizing a b with
  | zero => cases ok
  | succ k ih =>
    unfold query at ok
    split at ok
    · rename_i exactCode
      obtain rfl := eqTy_sound _ _ exactCode
      exact Common.subtype_refl _
    · split at ok
      · exact bottom_subtype _
      · exact subtype_top _
      · exact Common.exactEmpty_below_width
      · exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        exact (union_le_iff _ _ _).mpr ⟨ih _ _ l,ih _ _ r⟩
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        exact (inter_upper_iff _ _ _).mpr ⟨ih _ _ l,ih _ _ r⟩
      · rcases Bool.or_eq_true_iff.mp ok with l|r
        · exact Common.subtype_trans (ih _ _ l)
            ((union_le_iff _ _ _).mp (Common.subtype_refl _) |>.1)
        · exact Common.subtype_trans (ih _ _ r)
            ((union_le_iff _ _ _).mp (Common.subtype_refl _) |>.2)
      · rcases Bool.or_eq_true_iff.mp ok with l|r
        · exact Common.subtype_trans (upper_left _ _) (ih _ _ l)
        · exact Common.subtype_trans (upper_right _ _) (ih _ _ r)
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        exact (Common.common_pair_iff _ _ _ _).mpr ⟨ih _ _ l,ih _ _ r⟩
      · obtain ⟨lbl,ty⟩ := Bool.and_eq_true_iff.mp ok
        obtain rfl := eq_of_beq lbl
        exact (Common.common_variant_iff _ _ _).mpr (ih _ _ ty)
      · obtain ⟨h,rv⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨hh,p⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨q,ru⟩ := Bool.and_eq_true_iff.mp hh
        exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
          ⟨ih _ _ q,rowLE_sound _ _ ρ ru,ih _ _ p,rowLE_sound _ _ ρ rv⟩
      · cases ok

def weight : TyTerm α → Nat
  | .pair x y | .union x y | .inter x y | .record _ x y | .recordDefault _ x y | .arrow x _ y _ =>
    1 + weight x + weight y
  | .variant _ x | .required _ x => 1 + weight x
  | _ => 1

def valueLE [DecidableEq α] (a b : TyTerm α) : Bool :=
  query (weight a + weight b + 1) a b

theorem valueLE_sound [DecidableEq α] (a b : TyTerm α) (ρ : α → Computation)
    (ok : valueLE a b = true) : Common.Subtype (a.eval Common.model ρ) (b.eval Common.model ρ) :=
  query_sound _ a b ρ ok

theorem known_application_le_source {S : List CommonEffectRecursiveSource.SemanticSignature}
    {Γ : List (CommonEffectRecursiveSource.Binding s)} {f x : CommonEffectRecursiveSource.Expr s}
    {a d r : Computation} {e : Common.Row}
    (callee : Yulang.I144.C690.LetComposition.Minimum S Γ f (fnValue d r e))
    (argument : Yulang.I144.C690.LetComposition.Minimum S Γ x a)
    (fits : Comp.le Common.model a d) :
    Yulang.I144.C690.LetComposition.Minimum S Γ (.app f x) (Yulang.I145.C697.Arrow.evalRows e r) := by
  intro out
  rw [CommonEffectRecursiveSource.Typing.app_iff]
  refine Iff.trans (b := Yulang.I145.C697.Arrow.readApp (fnValue d r e) a out) ?_ ?_
  · constructor
    · rintro ⟨x,y,fx,known,passed,below⟩
      exact ⟨x,y,fx,(callee _).mp known,(argument _).mp passed,below⟩
    · rintro ⟨x,y,fx,known,passed,below⟩
      exact ⟨x,y,fx,(callee _).mpr known,(argument _).mpr passed,below⟩
  · exact (Yulang.I145.C697.Arrow.fixed_function d r a out e).trans
      ⟨And.right,fun h => ⟨fits,h⟩⟩

end Yulang.I146.C700.Subtype
