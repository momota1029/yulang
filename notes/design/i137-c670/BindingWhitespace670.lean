import RawBridgeGap670

namespace Dots.I137.C670
open Dots.I137.C669 Dots.I137.C667.Mask Dots.I137.C668

theorem horizontal_bytes_are_not_identifier_continuations
    (b : UInt8) (h : horizontalByte b = true) : asciiFieldByte b = false := by
  simp only [horizontalByte,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> decide

theorem binding_whitespace_exactly_preserves_the_authored_name
    (lead name beforeEq afterEq : Bytes)
    (ordinary : OrdinaryWord name)
    (required : lead ≠ [])
    (leading : horizontalOnly lead) (middle : horizontalOnly beforeEq)
    (following : horizontalOnly afterEq) :
    readBindingHead (109::121::(lead++name++beforeEq++61::afterEq)) = some name := by
  apply (binding_head_exact _ _).mpr
  let rest := beforeEq ++ (61::afterEq)
  let core := name ++ rest
  have outOfName (c : UInt8) (tail : Bytes) (look : rest = c::tail) :
      asciiFieldByte c = false := by
    cases beforeEq with
    | nil =>
      have eq : (61::afterEq : Bytes) = c::tail := look
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      decide
    | cons a as =>
      have eq : a::(as++61::afterEq) = c::tail := look
      obtain ⟨same,_⟩ := List.cons.inj eq
      subst c
      exact horizontal_bytes_are_not_identifier_continuations a (middle a (by simp))
  have nameRead : WordPrefix core name rest :=
    ⟨rfl,ordinary,ordinary_word_all_ascii ordinary,outOfName⟩
  have notScope : ScopeSeparates rest := by
    intro t h
    cases beforeEq with
    | nil => simp [rest] at h
    | cons x xs =>
      have eq : x = 58 := (List.cons.inj h).1
      have good := middle x (by simp)
      rw [eq] at good
      have fail : horizontalByte 58 = false := by decide
      simp [fail] at good
  have leadGap : Gap core [] core := no_leading_gap _ _ (.bare nameRead notScope)
  have spacing : Gap (lead ++ core) lead core := ⟨rfl,leading,leadGap.2.2⟩
  have equalsGap : Gap rest beforeEq (61::afterEq) := by
    exact ⟨rfl,middle,fun x xs same => by cases same; decide⟩
  refine ⟨lead++core,lead,core,rest,beforeEq,afterEq,?_,spacing,required,nameRead,equalsGap,following⟩
  simp [core,rest,List.append_assoc]

#print axioms horizontal_bytes_are_not_identifier_continuations
#print axioms binding_whitespace_exactly_preserves_the_authored_name
end Dots.I137.C670
