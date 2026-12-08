import Yulang.I145TailInversionC697

/-! A row-language representability result, not an assertion about all
value-type schemes: arbitrary set-of-occurrence rows paired
contravariantly/covariantly cannot express the handler bound using
only rigid raw heads plus joins of unrestricted parameters. -/
namespace Yulang.I145.C697.Tail

open Common CommonSignedRows
open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (rowSlots)

abbrev Plain (α : Type) := RowTerm (Named.Slot α)

def rowValue (n : Nat) (v : α → Row) (t : Plain α) : Row :=
  t.eval Common.model (Named.decode n (fun a => (.base .unit,v a)))

theorem known_rank (p : Occurrence) (n d : Nat) (notRank : p.2.length ≠ n) :
    ¬ ((commonAlgebra n).head d) p := by
  intro found
  exact notRank (embedRow_coordinate_length _ _ found)

theorem membership_if_other_rank (p : Occurrence) (n : Nat) (notRank : p.2.length ≠ n)
    (v : α → Row) (t : Plain α) :
    rowValue n v t p ↔ ∃ a, Named.Slot.parameter a ∈ rowSlots t ∧ v a p := by
  induction t with
  | empty =>
    exact ⟨False.elim,fun ⟨_,h,_⟩ => by cases h⟩
  | var slot =>
    cases slot with
    | parameter a =>
      exact ⟨fun h => ⟨a,List.mem_cons_self,h⟩,fun ⟨b,m,h⟩ => by
        have eq := Named.Slot.parameter.inj (List.mem_singleton.mp m)
        exact eq ▸ h⟩
    | operation d =>
      exact ⟨fun h => False.elim (known_rank p n d notRank h),
        fun ⟨a,m,_⟩ => by cases (List.mem_singleton.mp m)⟩
  | join a b ha hb =>
    constructor
    · intro h
      obtain ha' | hb' := show rowValue n v a p ∨ rowValue n v b p from h
      · obtain ⟨j,mem,ev⟩ := ha.mp ha'
        exact ⟨j,List.mem_append_left _ mem,ev⟩
      · obtain ⟨j,mem,ev⟩ := hb.mp hb'
        exact ⟨j,List.mem_append_right _ mem,ev⟩
    · rintro ⟨j,mem,ev⟩
      exact (List.mem_append.mp mem).elim (fun m => .inl (ha.mpr ⟨j,m,ev⟩))
        (fun m => .inr (hb.mpr ⟨j,m,ev⟩))

def RowSound (n key : Nat) (input output : Plain α) : Prop :=
  ∀ v : α → Row, rowLe (commonResidual [key] (rowValue n v input)) (rowValue n v output)

def Covers (n : Nat) (input output : Plain α) (actualInput actualOutput : Row) : Prop :=
  ∃ v : α → Row, rowLe actualInput (rowValue n v input) ∧ rowLe (rowValue n v output) actualOutput

theorem input_parameter_must_be_output (n key : Nat) (a b : Plain α) (sound : RowSound n key a b)
    (j : α) (present : Named.Slot.parameter j ∈ rowSlots a) :
    Named.Slot.parameter j ∈ rowSlots b := by
  classical
  let witness := extraRank n (key+1)
  let valuation : α → Row := fun i p => i = j ∧ p = witness
  have wrongRank : witness.2.length ≠ n := by simp [witness,extraRank]
  have yes := membership_if_other_rank witness n wrongRank valuation a
  have noCut : ¬ Capturable [key] witness := by
    intro h
    have eq : key+1 = key := List.mem_singleton.mp h.1
    omega
  have found := sound valuation witness ⟨yes.mpr ⟨j,present,rfl,rfl⟩,noCut⟩
  obtain ⟨i,m,h,_⟩ := (membership_if_other_rank witness n wrongRank valuation b).mp found
  exact h ▸ m

/-- The same admissible *row pair* witnesses failure of every sound scheme
in this bare join grammar, not just a failure of one guessed rendering. -/
theorem there_is_no_sound_bare_cover (n key : Nat) (a b : Plain α)
    (sound : RowSound n key a b) :
    ¬ Covers n a b (singleton (extraRank n key)) rowEmpty := by
  rintro ⟨v,dom,out⟩
  let point := extraRank n key
  have wrongRank : point.2.length ≠ n := by simp [point,extraRank]
  obtain ⟨j,seen,h⟩ := (membership_if_other_rank point n wrongRank v a).mp (dom point rfl)
  have stays := input_parameter_must_be_output n key a b sound j seen
  exact out point ((membership_if_other_rank point n wrongRank v b).mpr ⟨j,stays,h⟩)

theorem no_bare_join_pair_represents_subtraction (n key : Nat) :
    ¬ ∃ a b : Plain α, RowSound n key a b ∧
      ∀ r s, rowLe (commonResidual [key] r) s → Covers n a b r s := by
  rintro ⟨a,b,sound,complete⟩
  exact there_is_no_sound_bare_cover n key a b sound (complete _ _ (extraRank_removed n key))

end Yulang.I145.C697.Tail
