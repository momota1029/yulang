import WholeRelocation669

namespace Dots.I137.C669
open I137Observer662

def offsetSpan (bytes : Nat) (s : Span) : Span := ⟨bytes+s.lo,bytes+s.hi⟩

def offsetRecovery (bytes nodes : Nat) (r : Recovery) : Recovery :=
  ⟨r.origin.map (nodes + ·), offsetSpan bytes r.extent⟩

theorem shifted_touch_exact (bytes : Nat) (w r : Span) :
    PhysicalTouch (offsetSpan bytes w) (offsetSpan bytes r) ↔ PhysicalTouch w r := by
  simp [PhysicalTouch,offsetSpan]

theorem shifted_interference_exact (bytes nodes oldRank : Nat) (w : Span) (r : Recovery) :
    Interferes (offsetSpan bytes w) (nodes+oldRank) (offsetRecovery bytes nodes r) ↔
    Interferes w oldRank r := by
  rcases r with ⟨o,e⟩
  cases o <;> simp [Interferes,offsetRecovery,shifted_touch_exact]

def combineRecovery (bytes nodes : Nat) (priorFacts old : Option (List Recovery)) :
    Option (List Recovery) := do
  let x ← priorFacts
  let y ← old
  return x ++ y.map (offsetRecovery bytes nodes)

theorem combined_recovery_exact (bytes nodes oldRank : Nat) (w : Span)
    (p old : Option (List Recovery)) :
    recoverySafe (combineRecovery bytes nodes p old) (offsetSpan bytes w) (nodes+oldRank) =
      (recoverySafe p (offsetSpan bytes w) (nodes+oldRank) && recoverySafe old w oldRank) := by
  cases p with
  | none => rfl
  | some priorFacts =>
    cases old with
    | none => simp [combineRecovery,recoverySafe,Option.any]
    | some earlier =>
      have e : ∀ r : Recovery,
          (!decide (Interferes (offsetSpan bytes w) (nodes+oldRank) (offsetRecovery bytes nodes r))) =
          (!decide (Interferes w oldRank r)) := by
        intro r
        simp [shifted_interference_exact]
      simp [combineRecovery,recoverySafe,Option.any,List.all_append,List.all_map,Function.comp_def,e]

/-- A new prefix projection can only be discarded with a real positional
separation argument. A zero-width event on the new call's left boundary
does not satisfy this hypothesis, even with an unrelated (or absent) owner. -/
theorem foreign_left_prefix_is_safe (bytes nodes oldRank : Nat) (w : Span)
    (p : List Recovery)
    (separated : ∀ r ∈ p, (∀ k, r.origin = some k → k < nodes) ∧
      (r.extent.hi < (offsetSpan bytes w).lo ∨
        (r.extent.lo < r.extent.hi ∧ r.extent.hi ≤ (offsetSpan bytes w).lo))) :
    recoverySafe (some p) (offsetSpan bytes w) (nodes+oldRank) = true := by
  apply (recovery_safe_iff _ _ _).mpr
  refine ⟨p,rfl,?_⟩
  intro r mem
  obtain ⟨earlier,safe⟩ := separated r mem
  rintro (owned|hit)
  · have h := earlier _ owned; omega
  · unfold PhysicalTouch at hit
    rcases hit with ⟨empty,ge,_⟩ | ⟨size,_,ge⟩
    · omega
    · omega

theorem safe_prefix_reduces_to_original (bytes nodes oldRank : Nat) (w : Span)
    (p : List Recovery) (old : Option (List Recovery))
    (safe : recoverySafe (some p) (offsetSpan bytes w) (nodes+oldRank) = true) :
    recoverySafe (combineRecovery bytes nodes (some p) old) (offsetSpan bytes w) (nodes+oldRank) =
      recoverySafe old w oldRank := by
  simp [combined_recovery_exact,safe]

theorem a_zero_width_prefix_at_left_remains_blocking
    (bytes nodes oldRank : Nat) (w : Span) (s : Option Nat)
    (positive : w.lo ≤ w.hi) (p : List Recovery) (old : Option (List Recovery))
    (hex : (⟨s,⟨bytes+w.lo,bytes+w.lo⟩⟩ : Recovery) ∈ p) :
    recoverySafe (combineRecovery bytes nodes (some p) old) (offsetSpan bytes w) (nodes+oldRank) = false := by
  have nope : recoverySafe (some p) (offsetSpan bytes w) (nodes+oldRank) = false := by
    cases yes : recoverySafe (some p) (offsetSpan bytes w) (nodes+oldRank)
    · rfl
    · obtain ⟨rr,eq,z⟩ := (recovery_safe_iff _ _ _).mp yes
      cases eq
      exact False.elim (z _ hex (Or.inr (Or.inl ⟨rfl,Nat.le_refl _,Nat.add_le_add_left positive _⟩)))
  simp [combined_recovery_exact,nope]

open Dots.I137.C666.RootOrdinal

def moveHit (rawDelta rankDelta : Nat) (p : Hit) : Hit :=
  (rawDelta+p.1,rankDelta+p.2)

theorem hits_bases_add (xs : List RootChild) (a b da db : Nat) :
    hitsFrom (da+a) (db+b) xs = (hitsFrom a b xs).map (moveHit da db) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | token =>
      simpa [hitsFrom,Nat.add_assoc] using ih (a+1) b
    | node m =>
      cases m
      · simpa [hitsFrom,Nat.add_assoc] using ih (a+1) (b+1)
      · simp only [hitsFrom,List.map_cons,moveHit,List.cons.injEq,true_and]
        simpa only [Nat.add_assoc] using ih (a+1) (b+1)

theorem hits_over_unmarked_prepend (p xs : List RootChild) (a b : Nat)
    (unmarked : RootChild.node true ∉ p) :
    hitsFrom a b (p++xs) =
      hitsFrom (a+p.length) (b+nodeCount (p.map isNode)) xs := by
  induction p generalizing a b with
  | nil => simp [nodeCount]
  | cons x p ih =>
    have tail : RootChild.node true ∉ p := fun h => unmarked (List.mem_cons_of_mem _ h)
    cases x with
    | token =>
      simpa [hitsFrom,nodeCount,isNode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) b tail
    | node m =>
      cases m
      · simpa [hitsFrom,nodeCount,isNode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) (b+1) tail
      · exact False.elim (unmarked (by simp))

theorem selected_with_unmarked_prepend (p xs : List RootChild)
    (unmarked : RootChild.node true ∉ p) :
    select (p++xs) = (select xs).map (moveHit p.length (nodeCount (p.map isNode))) := by
  have e : hits (p++xs) = (hits xs).map (moveHit p.length (nodeCount (p.map isNode))) := by
    unfold hits
    rw [hits_over_unmarked_prepend _ _ _ _ unmarked]
    simpa using hits_bases_add xs 0 0 p.length (nodeCount (p.map isNode))
  unfold select
  rw [e]
  cases h : hits xs with
  | nil => rfl
  | cons hit tail => cases tail <;> rfl

def selectAndRecover (xs : List RootChild) (projection : Option (List Recovery)) (w : Span) :
    Option Hit := do
  let hit ← select xs
  if recoverySafe projection w hit.2 then some hit else none

theorem combined_select_and_recover (pre suffix : List RootChild)
    (before after : Option (List Recovery)) (w : Span) (bytes : Nat)
    (unmarked : RootChild.node true ∉ pre) :
    let count := nodeCount (pre.map isNode)
    selectAndRecover (pre++suffix) (combineRecovery bytes count before after) (offsetSpan bytes w) =
      (selectAndRecover suffix after w).bind (fun h =>
        let moved := moveHit pre.length count h
        if recoverySafe before (offsetSpan bytes w) moved.2 then some moved else none) := by
  dsimp
  rw [selectAndRecover,selected_with_unmarked_prepend _ _ unmarked]
  cases s : select suffix with
  | none => simp [selectAndRecover,s]
  | some t =>
    simp only [selectAndRecover,s,Option.map_some,Option.bind_eq_bind,Option.bind_some,moveHit]
    rw [combined_recovery_exact]
    cases recoverySafe after w t.2
    · simp
    · simp only [Bool.and_true,ite_true,Option.bind_some]
      split <;> simp_all

#print axioms shifted_touch_exact
#print axioms shifted_interference_exact
#print axioms combined_recovery_exact
#print axioms foreign_left_prefix_is_safe
#print axioms safe_prefix_reduces_to_original
#print axioms a_zero_width_prefix_at_left_remains_blocking
#print axioms hits_bases_add
#print axioms hits_over_unmarked_prepend
#print axioms selected_with_unmarked_prepend
#print axioms combined_select_and_recover
end Dots.I137.C669
