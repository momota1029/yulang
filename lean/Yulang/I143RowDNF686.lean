import Yulang.I143SymbolicDomain686

namespace Yulang.I143.C686.RowDNF
open Common (Row Occurrence rowLe)
open C681.Rectangles (T)
open RowObservation (rowFold inAt outGap)

def product {α : Type} (A B : List (List α)) : List (List α) :=
  A.flatMap (fun a => B.map (fun b => a ++ b))

def forms (b : Bool) : T → List (List Row)
  | .bottom => [[]]
  | .arrow _ ri _ ro => [[if b then ro else ri]]
  | .union u v => product (forms b u) (forms b v)
  | .inter u v => forms b u ++ forms b v
  | .mask _ u => forms b u
  | _ => []

def tested (P : Row → Prop) (S : List (List Row)) : Prop :=
  ∃ C ∈ S, ∀ R ∈ C, P R

private theorem tested_product (P : Row → Prop) (A B : List (List Row)) :
    tested P (product A B) ↔ tested P A ∧ tested P B := by
  constructor
  · rintro ⟨C,found,yes⟩
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp found
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨a,ha,fun R found => yes R (List.mem_append_left _ found)⟩,
      ⟨b,hb,fun R found => yes R (List.mem_append_right _ found)⟩⟩
  · rintro ⟨⟨a,ha,left⟩,⟨b,hb,right⟩⟩
    refine ⟨a ++ b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
    intro R m
    exact (List.mem_append.mp m).elim (left R) (right R)

private theorem tested_append (P : Row → Prop) (A B : List (List Row)) :
    tested P (A ++ B) ↔ tested P A ∨ tested P B := by
  constructor
  · rintro ⟨C,h,yes⟩
    exact (List.mem_append.mp h).elim (fun m => Or.inl ⟨C,m,yes⟩) (fun m => Or.inr ⟨C,m,yes⟩)
  · rintro (⟨C,h,yes⟩ | ⟨C,h,yes⟩)
    · exact ⟨C,List.mem_append_left _ h,yes⟩
    · exact ⟨C,List.mem_append_right _ h,yes⟩

theorem exact (b : Bool) (P : Row → Prop) (D : T) :
    rowFold b P D ↔ tested P (forms b D) := by
  induction D with
  | union a c ihA ihB => exact (and_congr ihA ihB).trans (tested_product P _ _).symm
  | inter a c ihA ihB => exact (or_congr ihA ihB).trans (tested_append P _ _).symm
  | mask _ t ih => exact ih
  | _ => simp [forms,rowFold,tested]

def meet (C : List Row) : Row := fun x => ∀ R ∈ C, R x
def join (C : List Row) : Row := fun x => ∃ R ∈ C, R x

theorem input_branches (D : T) (I : Row) :
    (∀ p, inAt D p → I p) ↔ ∀ C ∈ forms false D, rowLe (meet C) I := by
  constructor
  · intro h C m p yes
    exact h p ((exact false _ D).mpr ⟨C,m,yes⟩)
  · intro h p yes
    obtain ⟨C,m,all⟩ := (exact false _ D).mp yes
    exact h C m p all

theorem output_branches (D : T) (R : Row) :
    (∀ p, outGap D p → ¬ R p) ↔ ∀ C ∈ forms true D, rowLe R (join C) := by
  constructor
  · intro h C m p yes
    apply Classical.byContradiction
    intro absent
    have gap : outGap D p :=
      (exact true _ D).mpr ⟨C,m,fun r mr hr => absent ⟨r,mr,hr⟩⟩
    exact h p gap yes
  · intro h p gap present
    obtain ⟨C,m,all⟩ := (exact true _ D).mp gap
    obtain ⟨r,mr,q⟩ := h C m p present
    exact all r mr q

theorem shell_branches (D : T) (I R : Row) :
    SymbolicShell.Requirements D I R ↔ C685.HeadDecision.without D = false ∧
      (∀ C ∈ forms false D, rowLe (meet C) I) ∧ (∀ C ∈ forms true D, rowLe R (join C)) :=
  ⟨fun h => ⟨h.roles,(input_branches D I).mp h.input,(output_branches D R).mp h.output⟩,
    fun ⟨h,i,o⟩ => ⟨h,(input_branches D I).mpr i,(output_branches D R).mpr o⟩⟩

open Core.PresenceGeneration (RowTerm)
open CommonEffectRequestGeneration (Computation)

def joinTerms : List (RowTerm α) → RowTerm α
  | [] => .empty
  | x :: xs => .join x (joinTerms xs)

theorem joinTerms_exact (C : List (RowTerm α)) (e : α → Computation) :
    (joinTerms C).eval Common.model e = join (C.map (fun t => t.eval Common.model e)) := by
  induction C with
  | nil =>
    funext p
    apply propext
    simp [joinTerms,RowTerm.eval,Common.model,Common.rowEmpty,join]
  | cons t ts ih =>
    change Common.rowJoin (t.eval Common.model e) ((joinTerms ts).eval Common.model e) = _
    rw [ih]
    funext p
    apply propext
    change ((t.eval Common.model e) p ∨ ∃ r ∈ (ts.map (fun t => t.eval Common.model e)), r p) ↔
      ∃ r ∈ (t.eval Common.model e) :: (ts.map (fun t => t.eval Common.model e)), r p
    constructor
    · rintro (h | ⟨r,m,h⟩)
      · exact ⟨_,List.mem_cons_self,h⟩
      · exact ⟨r,List.mem_cons_of_mem _ m,h⟩
    · rintro ⟨r,m,h⟩
      rcases List.mem_cons.mp m with rfl | yes
      · exact Or.inl h
      · exact Or.inr ⟨r,yes,h⟩

end Yulang.I143.C686.RowDNF
