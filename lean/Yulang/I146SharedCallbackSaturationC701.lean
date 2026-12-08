import Yulang.I146SharedCallbackSourceC701

/-! Shared-tail saturation for every source witness of the trace, and
the converse for every instantiation of the public intersection type. -/
namespace Yulang.I146.C701.Callback

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Emitter (join_idem)
open Yulang.I145.C697.Tail (allHandled residual_iff_join)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)
open Common (rowEmpty rowJoin rowLe rowLe_refl subtype_refl subtype_trans)
open CommonSignedRows (commonResidual)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

theorem residual_rows_iff (p : Trace table key) (f : Common.Row) (ρ : Results)
    (j : Nat) (tail : Common.Row) :
    rowLe (p.residual f ρ j) tail ↔
      ∀ k, j ≤ k → k < j+p.count → rowLe (commonResidual [key] (rowJoin f (ρ k).2)) tail := by
  induction p generalizing j with
  | leaf op ref look exact perm allowed b =>
    constructor
    · intro h k lo hi
      have eq : k = j := by simp only [Trace.count] at hi; omega
      subst k
      exact h
    · intro all
      exact all j (Nat.le_refl _) (Nat.lt_succ_self _)
  | pair a b ia ib =>
    rw [Trace.residual,Common.rowJoin_le_iff,ia,ib]
    constructor
    · rintro ⟨left,right⟩ k lo hi
      simp only [Trace.count] at hi
      by_cases earlier : k < j+a.count
      · exact left k lo earlier
      · exact right k (by omega) (by omega)
    · intro all
      exact ⟨fun k lo hi => all k lo (by simp only [Trace.count]; omega),
        fun k lo hi => all k (by omega) (by simp only [Trace.count]; omega)⟩

def meetRest (first : Common.Ty) (rest : List Common.Ty) : Common.Ty :=
  rest.foldl (fun a b => (.inter a b : Common.Ty)) first

def meet (xs : List Common.Ty) : Common.Ty :=
  match xs with
  | [] => .top
  | first::rest => meetRest first rest

theorem meet_rest_spec (x first : Common.Ty) (rest : List Common.Ty) :
    Common.Subtype x (meetRest first rest) ↔
      Common.Subtype x first ∧ ∀ t ∈ rest, Common.Subtype x t := by
  induction rest generalizing first with
  | nil =>
    exact ⟨fun h => ⟨h,fun _ no => by cases no⟩,fun h => h.1⟩
  | cons a tail ih =>
    change Common.Subtype x (meetRest (.inter first a) tail) ↔ _
    rw [ih,inter_upper_iff]
    constructor
    · rintro ⟨⟨left,now⟩,remaining⟩
      exact ⟨left,fun y got => (List.mem_cons.mp got).elim (fun same => same.symm ▸ now) (remaining y)⟩
    · rintro ⟨first,rest⟩
      exact ⟨⟨first,rest a List.mem_cons_self⟩,fun y got => rest y (List.mem_cons.mpr (.inr got))⟩

theorem meet_spec (x : Common.Ty) (ys : List Common.Ty) :
    Common.Subtype x (meet ys) ↔ ∀ y ∈ ys, Common.Subtype x y := by
  cases ys with
  | nil =>
    constructor
    · intro _ _ no; cases no
    · intro _; exact subtype_top _
  | cons a rest =>
    refine (meet_rest_spec x a rest).trans ?_
    constructor
    · rintro ⟨left,others⟩ y got
      exact (List.mem_cons.mp got).elim (fun e => e.symm ▸ left) (others y)
    · exact fun all => ⟨all _ List.mem_cons_self,fun y m => all y (List.mem_cons.mpr (.inr m))⟩

def headTail (key : Nat) (tail : Common.Row) := rowJoin (allHandled [key]) tail

def callTy (val : Common.Ty) (h : Common.Row) : Common.Ty :=
  Comp.arrow Common.model unitInput (val,h)

def domain (p : Trace table key) (vals : Values) (j : Nat) (tail : Common.Row) : Computation :=
  (meet ((List.range' j p.count).map (fun k => callTy (vals k) (headTail key tail))),headTail key tail)

def saturation (p : Trace table key) (vals : Values) (j : Nat) (tail : Common.Row) : Computation :=
  fnValue (domain p vals j tail) (p.value vals j,tail) rowEmpty

theorem all_called_rows_weaken_to_one (p : Trace table key) (f : Computation) (ρ : Results)
    (j : Nat) (tail : Common.Row)
    (fits : Obligations p f ρ j) (upper : rowLe (p.residual f.2 ρ j) tail) :
    Comp.le Common.model f (domain p (fun k => (ρ k).1) j tail) := by
  have residuals := (residual_rows_iff p f.2 ρ j tail).mp upper
  have upto (k : Nat) (lo : j ≤ k) (hi : k < j+p.count) :
      rowLe (rowJoin f.2 (ρ k).2) (headTail key tail) :=
    (residual_iff_join [_] _ _).mp (residuals k lo hi)
  constructor
  · apply (meet_spec _ _).mpr
    intro ty need
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp need
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp range
    have weaken := (arrow_le unitInput (ρ k) unitInput ((ρ k).1,headTail key tail) rowEmpty rowEmpty).mpr
      ⟨comp_refl _,⟨subtype_refl _,fun x seen => upto k lo hi x (.inr seen)⟩,rowLe_refl _⟩
    exact subtype_trans (fits k lo hi) weaken.1
  · have positive := count_positive p
    have bound := upto j (Nat.le_refl _) (by omega)
    exact fun q old => bound q (.inl old)

theorem saturated_has_each_call (p : Trace table key) (vals : Values) (j : Nat) (tail : Common.Row) :
    Obligations p (domain p vals j tail) (fun k => (vals k,headTail key tail)) j := by
  intro k lo hi
  have reflex := subtype_refl (domain p vals j tail).1
  have arrows := (meet_spec _ _).mp reflex
  exact arrows _ (List.mem_map.mpr ⟨k,List.mem_range'_1.mpr ⟨lo,hi⟩,rfl⟩)

theorem saturated_residual_is_below_tail (p : Trace table key) (vals : Values) (j : Nat) (tail : Common.Row) :
    rowLe (p.residual (headTail key tail) (fun k => (vals k,headTail key tail)) j) tail := by
  apply (residual_rows_iff p _ _ j tail).mpr
  intro k _ _
  change rowLe (commonResidual [key] (rowJoin (headTail key tail) (headTail key tail))) tail
  rw [join_idem]
  exact (residual_iff_join [key] _ _).mpr (rowLe_refl _)

theorem shared_tail_covers_all_results (p : Trace table key) (v : Fin n → Common.Ty)
    (j : Nat) (out : Computation) :
    Typed (Program.family (s := 1) p.input) v out ↔
      ∃ (vals : Values) (tail : Common.Row), Comp.le Common.model (saturation p vals j tail) out := by
  change Typing (SymbolicTyping.semantics table v) [] (.lam p.ast.embed) out ↔ _
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨f,res,typed,outer⟩
    obtain ⟨ρ,checks,lower⟩ := (source_body_models p v f j res).mp typed
    let tail := p.residual f.2 ρ j
    have below := all_called_rows_weaken_to_one p f ρ j tail checks (rowLe_refl _)
    exact ⟨fun k => (ρ k).1,tail,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨below,lower,rowLe_refl _⟩) outer⟩
  · rintro ⟨vals,tail,above⟩
    let d := domain p vals j tail
    let ρ : Results := fun k => (vals k,headTail key tail)
    have lower : Comp.le Common.model (result p d.2 ρ j) (p.value vals j,tail) :=
      ⟨subtype_refl _,saturated_residual_is_below_tail p vals j tail⟩
    refine ⟨d,(p.value vals j,tail),(source_body_models p v d j _).mpr
      ⟨ρ,saturated_has_each_call p vals j tail,lower⟩,above⟩

end Yulang.I146.C701.Callback
