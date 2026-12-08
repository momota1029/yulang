import Yulang.I145RowCodeSymmetryC697

/-! The actual I-145 candidate AST is not invariant under a row automorphism
that fixes every named raw operation of source arity 1. No family of plain
CompTerms with freely quantified computation slots and rigid raw names,
even with arbitrary intersections/value constructors/regular parameters,
can represent its full declared type set. This is a theorem about that
readback language and the present arbitrary-arity Common row carrier. -/
namespace Yulang.I145.C697.Tail.Obstruction

open Common CommonSignedRows
open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open RowSymmetry
open Actual
open Yulang.I144

def left : Occurrence := extraRank 1 71
def right : Occurrence := extraRank 1 72

theorem unequal : left ≠ right := by decide +kernel

def permute (a b : Occurrence) (p : Occurrence) : Occurrence :=
  if p = a then b else if p = b then a else p

theorem permute_involution (a b : Occurrence) (p : Occurrence) :
    permute a b (permute a b p) = p := by
  by_cases e : a = b
  · subst b
    simp only [permute]
    split <;> simp_all
  · by_cases q : p = a
    · subst p
      simp [permute,Ne.symm e]
    · by_cases r : p = b
      · subst p
        simp [permute,q]
      · simp [permute,q,r]

def moved (r : Row) : Row := fun p => r (permute left right p)

theorem moved_twice (r : Row) : moved (moved r) = r :=
  funext fun p => congrArg r (permute_involution left right p)

theorem moved_empty : moved rowEmpty = rowEmpty := rfl
theorem moved_join (a b : Row) : moved (rowJoin a b) = rowJoin (moved a) (moved b) := rfl

theorem moved_le (a b : Row) : rowLe (moved a) (moved b) ↔ rowLe a b := by
  constructor
  · intro g p h
    have eq := permute_involution left right p
    have y : moved a (permute left right p) := by
      change a (permute left right (permute left right p))
      exact Eq.mpr (congrArg a eq) h
    have x := g _ y
    change b (permute left right (permute left right p)) at x
    exact Eq.mp (congrArg b eq) x
  · exact fun g p h => g _ h

theorem length_left : left.2.length ≠ 1 := by decide +kernel
theorem length_right : right.2.length ≠ 1 := by decide +kernel

theorem every_declared_head_fixed (d : Nat) :
    moved (embedRow [Directed.raw (n := 1) d]) = embedRow [Directed.raw (n := 1) d] := by
  funext p
  apply propext
  change embedRow [Directed.raw (n := 1) d] (permute left right p) ↔
    embedRow [Directed.raw (n := 1) d] p
  by_cases l : p = left
  · subst p
    have eq : permute left right left = right := by simp [permute]
    rw [eq]
    exact ⟨fun h => False.elim (length_right (embedRow_coordinate_length _ _ h)),
      fun h => False.elim (length_left (embedRow_coordinate_length _ _ h))⟩
  · by_cases r : p = right
    · subst p
      have eq : permute left right right = left := by simp [permute,Ne.symm unequal]
      rw [eq]
      exact ⟨fun h => False.elim (length_left (embedRow_coordinate_length _ _ h)),
        fun h => False.elim (length_right (embedRow_coordinate_length _ _ h))⟩
    · simp [permute,l,r]

theorem moved_left : moved (singleton left) = singleton right := by
  funext p
  apply propext
  change permute left right p = left ↔ p = right
  constructor
  · intro h
    have eq : permute left right left = right := by simp [permute]
    have src := congrArg (permute left right) h
    rwa [permute_involution,eq] at src
  · rintro rfl
    simp [permute,Ne.symm unequal]

def Up (c : CompTerm (Named.Slot α)) (out : Computation) : Prop :=
  ∃ γ : α → Computation,
    Comp.le Common.model (c.eval Common.model (Named.decode 1 γ)) out

theorem named_eval_moves (c : CompTerm (Named.Slot α)) (γ : α → Computation) :
    ∃ δ : α → Computation, CompPair moved (c.eval Common.model (Named.decode 1 γ))
      (c.eval Common.model (Named.decode 1 δ)) := by
  let δ := fun a => Classical.choose (transport_comp moved (γ a))
  have chosen a : CompPair moved (γ a) (δ a) := Classical.choose_spec (transport_comp moved (γ a))
  refine ⟨δ,code_pair moved moved_empty moved_join _ _ ?_ c⟩
  intro key
  cases key with
  | parameter a => exact chosen a
  | operation d => exact ⟨fun _ => rfl,(every_declared_head_fixed d).symm⟩

theorem Up.closed_under_move (c : CompTerm (Named.Slot α)) {x y : Computation}
    (h : CompPair moved x y) :
    Up c x → Up c y := by
  rintro ⟨γ,typed⟩
  obtain ⟨δ,step⟩ := named_eval_moves c γ
  exact ⟨δ,(comp_sub_pair moved moved_twice moved_le step h).mpr typed⟩

def probeCode : CompTerm Unit :=
  .pure (.arrow (.arrow (.base .unit) .empty (.base .unit) (.var ())) .empty (.base .unit) .empty)

theorem target_pair :
    CompPair moved (target (singleton left) rowEmpty) (target (singleton right) rowEmpty) := by
  apply code_pair moved moved_empty moved_join
    (fun _ : Unit => unitEff (singleton left))
    (fun _ : Unit => unitEff (singleton right)) _ probeCode
  intro x
  exact ⟨fun _ => rfl,moved_left.symm⟩

theorem accepted_left :
    C690.Interface.Typed selected unitCenter (target (singleton left) rowEmpty) :=
  extra_rank_is_an_actual_typed_result 1

theorem denied_right :
    ¬ C690.Interface.Typed selected unitCenter (target (singleton right) rowEmpty) := by
  intro h
  have bound := (actual_row_slice _ _).mp h
  refine bound right ⟨rfl,?_⟩
  intro h
  have no : (72 : Nat) ≠ 71 := by decide
  exact no (List.mem_singleton.mp h.1)

/-- Any sound code in the tested representation must miss the same typed
result; no static collection helps, even an infinite one. -/
theorem sound_code_misses_typed_result (c : CompTerm (Named.Slot α))
    (sound : ∀ out, Up c out → C690.Interface.Typed selected unitCenter out) :
    ¬ Up c (target (singleton left) rowEmpty) :=
  fun h => denied_right (sound _ (Up.closed_under_move c target_pair h))

theorem no_exact_family_of_plain_codes (codes : ι → CompTerm (Named.Slot α)) :
    ¬ ∀ out, C690.Interface.Typed selected unitCenter out ↔ ∃ i, Up (codes i) out := by
  intro exact
  obtain ⟨i,hit⟩ := (exact _).mp accepted_left
  exact sound_code_misses_typed_result (codes i) (fun t h => (exact t).mpr ⟨i,h⟩) hit

end Yulang.I145.C697.Tail.Obstruction
