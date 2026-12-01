import Yulang.GeneralDeclarativeI65I74MixedExactFuelProjection506

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeSubstitution320 (logical logicals)

mutual
/-- Literal names in the substituted expression are in exactly the order of the
original ordinary projected reads. No decision about model equivalence is used. -/
theorem stored_logical_rhs_leaf_names_are_the_ordered_observed_values506
    (c : Nat → Capture) (lookupMode shapeMode : Mode) (code : Expr) :
    (logicalLookups506 shapeMode (logical c lookupMode code)).map Prod.fst =
      (logicalLookups506 lookupMode code).map (fun q => byMode (c q.1) q.2) := by
  cases code with
  | «variable» n => rfl
  | primitive k es =>
    exact stored_logical_rhs_forest_names_are_the_ordered_observed_values506 c lookupMode shapeMode es
  | nominal k es =>
    exact stored_logical_rhs_forest_names_are_the_ordered_observed_values506 c .actual .actual es
  | record k x y =>
    simp only [logical,logicalLookups506,List.map_append,
      stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode x,
      stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode y]
  | variant k x =>
    exact stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode x
  | join x y =>
    simp only [logical,logicalLookups506,List.map_append,
      stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode x,
      stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode y]
termination_by sizeOf code

theorem stored_logical_rhs_forest_names_are_the_ordered_observed_values506
    (c : Nat → Capture) (lookupMode shapeMode : Mode) (codes : List Expr) :
    (logicalListLookups506 shapeMode (logicals c lookupMode codes)).map Prod.fst =
      (logicalListLookups506 lookupMode codes).map (fun q => byMode (c q.1) q.2) := by
  cases codes with
  | nil => rfl
  | cons h rest =>
    simp only [logicals,logicalListLookups506,List.map_append,
      stored_logical_rhs_leaf_names_are_the_ordered_observed_values506 c lookupMode shapeMode h,
      stored_logical_rhs_forest_names_are_the_ordered_observed_values506 c lookupMode shapeMode rest]
termination_by sizeOf codes
end

abbrev OrdinaryKeyClaim506 := G06CaptureLookup506 × Nat

def orderedOrdinaryClaims506 (m : Mode) (code rhs : Expr) : List OrdinaryKeyClaim506 :=
  (logicalLookups506 m code).zip ((logicalLookups506 .actual rhs).map Prod.fst)

private theorem zip_with_own_map506 {A B : Type} (f : A → B) (xs : List A) :
    xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x,f x) :: (xs.zip (xs.map f)) = (x,f x) :: xs.map (fun z => (z,f z))
    rw [ih]

theorem exact_original_logical_rhs_supplies_its_full_ordered_claims506
    (c : Nat → Capture) (m : Mode) (e : Expr) :
    orderedOrdinaryClaims506 m e (logical c m e) =
      (logicalLookups506 m e).map (fun q => (q,byMode (c q.1) q.2)) := by
  unfold orderedOrdinaryClaims506
  rw [stored_logical_rhs_leaf_names_are_the_ordered_observed_values506]
  exact zip_with_own_map506 ..

/-- First original row claim for the observed projection. Unseen keys are just
certificate defaults, not proof of any semantics at those positions. -/
def readOrdinaryClaim506 (claims : List OrdinaryKeyClaim506) (q : G06CaptureLookup506) : Nat :=
  ((claims.find? (fun t => decide (t.1 = q))).map Prod.snd).getD 0

def captureFromOrdinaryClaims506 (claims : List OrdinaryKeyClaim506) (n : Nat) : Capture :=
  ⟨readOrdinaryClaim506 claims (n,.lower),readOrdinaryClaim506 claims (n,.actual),
    readOrdinaryClaim506 claims (n,.upper)⟩

theorem a_consistent_claim_is_read_at_its_exact_projection506
    (claims : List OrdinaryKeyClaim506) (c : Nat → Capture) (q : G06CaptureLookup506)
    (seen : q ∈ claims.map Prod.fst)
    (agrees : ∀ t ∈ claims, t.2 = byMode (c t.1.1) t.1.2) :
    byMode (captureFromOrdinaryClaims506 claims q.1) q.2 = byMode (c q.1) q.2 := by
  have exist : (claims.find? (fun t => decide (t.1 = q))).isSome = true := by
    rw [List.isSome_find?]
    obtain ⟨t,present,key⟩ := List.mem_map.mp seen
    exact List.any_eq_true.mpr ⟨t,present,decide_eq_true key⟩
  cases found : claims.find? (fun t => decide (t.1 = q)) with
  | none => simp [found] at exist
  | some t =>
    have keyBool : (fun k : OrdinaryKeyClaim506 => decide (k.1 = q)) t = true :=
      @List.find?_some OrdinaryKeyClaim506 (fun k => decide (k.1 = q)) t claims found
    have key : t.1 = q := of_decide_eq_true keyBool
    have bind := agrees t (List.mem_of_find?_eq_some found)
    rw [key] at bind
    rcases q with ⟨n,m⟩
    cases m <;> simpa [captureFromOrdinaryClaims506,byMode,readOrdinaryClaim506,found] using bind

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
