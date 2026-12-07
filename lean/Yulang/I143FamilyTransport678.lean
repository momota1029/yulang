import Yulang.Directed

/-! A scope-independent review lemma for symbolic family arguments.
Specialization may identify different arguments, so it does not in
general commute with selective handling. The frozen Nat-key core still
does not represent symbolic families; this module does not replace it. -/
namespace Yulang.I143.C678.FamilyTransport

open Directed (Occurrence Row Capturable shift residual)

variable {K L F O A B : Type} {n : Nat}

def arguments (f : A → B) (key : Effects.OperationKey F O A) :
    Effects.OperationKey F O B :=
  ⟨key.family, key.operation, key.arguments.map f⟩

def occurrence (f : K → L) (o : Occurrence n K) : Occurrence n L :=
  ⟨f o.key, o.weights⟩

theorem shift_transport (f : K → L) (scope : Fin n)
    (p : K → Bool) (q : L → Bool) (same : ∀ key, p key = q (f key))
    (amount : Int) (o : Occurrence n K) :
    occurrence f (shift scope p amount o) = shift scope q amount (occurrence f o) := by
  apply Occurrence.ext
  · rfl
  intro i
  by_cases h : i = scope ∧ q (f o.key) = false <;> simp [occurrence,shift,same,h]

/-- Exact criterion needed here: membership in the handled keys agrees on
every original *zero-weight* occurrence. Nonzero rows cannot be captured
before or after argument specialization. -/
theorem residual_transport [DecidableEq K] [DecidableEq L] (f : K → L)
    (handled : List K) (row : Row n K)
    (same : ∀ o ∈ row, (∀ i, o.weights i = 0) → (f o.key ∈ handled.map f ↔ o.key ∈ handled)) :
    (residual handled row).map (occurrence f) =
      residual (handled.map f) (row.map (occurrence f)) := by
  induction row with
  | nil => rfl
  | cons o more ih =>
    have preserved : Capturable handled o ↔ Capturable (handled.map f) (occurrence f o) := by
      constructor
      · rintro ⟨found,zero⟩
        exact ⟨(same o (List.mem_cons_self) zero).mpr found,zero⟩
      · rintro ⟨found,zero⟩
        exact ⟨(same o (List.mem_cons_self) zero).mp found,zero⟩
    have tail := ih (fun x h => same x (List.mem_cons_of_mem _ h))
    unfold residual at *
    simp only [List.filter_cons,List.map_cons]
    cases h : decide (Capturable handled o) with
    | false =>
      have notOld : ¬ Capturable handled o := by simpa using h
      have notNew : ¬ Capturable (handled.map f) (occurrence f o) := notOld ∘ preserved.mpr
      simp [notNew,tail]
    | true =>
      have old : Capturable handled o := of_decide_eq_true h
      simp [preserved.mp old,tail]

theorem residual_injective [DecidableEq K] [DecidableEq L] (f : K → L)
    (injective : ∀ ⦃x y⦄, f x = f y → x = y) (handled : List K) (row : Row n K) :
    (residual handled row).map (occurrence f) =
      residual (handled.map f) (row.map (occurrence f)) := by
  apply residual_transport
  intro o _ _
  constructor
  · intro found
    obtain ⟨k,member,same⟩ := List.mem_map.mp found
    exact injective same ▸ member
  · exact List.mem_map_of_mem

/-- Collision criterion for residual transport. Comparing lengths is
already sufficient: specialization can additionally capture occurrences,
never restore an occurrence already captured before specialization. -/
theorem residual_lengths [DecidableEq K] [DecidableEq L] (f : K → L)
    (handled : List K) (row : Row n K) :
    (residual (handled.map f) (row.map (occurrence f))).length ≤ (residual handled row).length ∧
      ((residual (handled.map f) (row.map (occurrence f))).length = (residual handled row).length ↔
        ∀ o ∈ row, Capturable (handled.map f) (occurrence f o) → Capturable handled o) := by
  induction row with
  | nil => simp [residual]
  | cons h t ih =>
    simp only [List.mem_cons,forall_eq_or_imp]
    by_cases old : Capturable handled h
    · have new : Capturable (handled.map f) (occurrence f h) :=
        ⟨List.mem_map_of_mem old.1, old.2⟩
      simpa [residual,old,new] using ih
    · by_cases new : Capturable (handled.map f) (occurrence f h)
      · simp only [residual,List.map_cons,List.filter_cons,old,new,decide_false,decide_true,
          Bool.not_true,Bool.not_false,↓reduceIte,List.length_cons,true_implies,false_and]
        have lt := Nat.lt_succ_of_le ih.1
        exact ⟨Nat.le_of_lt lt,⟨fun eq => (Nat.ne_of_lt lt eq).elim,False.elim⟩⟩
      · simpa [residual,old,new] using ih

theorem residual_transport_iff [DecidableEq K] [DecidableEq L] (f : K → L)
    (handled : List K) (row : Row n K) :
    (residual handled row).map (occurrence f) =
      residual (handled.map f) (row.map (occurrence f)) ↔
      ∀ o ∈ row, (∀ i, o.weights i = 0) → (f o.key ∈ handled.map f ↔ o.key ∈ handled) := by
  constructor
  · intro preserves o member zero
    have same := congrArg List.length preserves
    rw [List.length_map] at same
    have reflects := (residual_lengths f handled row).2.mp same.symm
    exact ⟨fun present => (reflects o member ⟨present,zero⟩).1, List.mem_map_of_mem⟩
  · exact residual_transport f handled row

private def family (a : Nat) : Effects.OperationKey Unit Unit Nat := ⟨(),(),[a]⟩
private def specialize : Effects.OperationKey Unit Unit Nat → Effects.OperationKey Unit Unit Unit :=
  arguments (fun _ => ())

/-- Two different centre names in the same operation may later specialize
to the same argument; subtracting the first key earlier leaves a raw
occurrence which the now-shared key would instead handle. -/
theorem centre_collision :
    (residual [family 0] ([Directed.raw (family 1)] : Row 1 _) : Row 1 _).map (occurrence specialize) ≠
      residual ([family 0].map specialize)
        (([Directed.raw (family 1)] : Row 1 _).map (occurrence specialize)) := by
  intro equal
  have lengths := congrArg List.length equal
  change (1 : Nat) = 0 at lengths
  exact Nat.noConfusion lengths

end Yulang.I143.C678.FamilyTransport
