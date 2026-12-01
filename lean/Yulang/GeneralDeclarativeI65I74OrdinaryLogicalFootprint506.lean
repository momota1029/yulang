import Yulang.GeneralDeclarativeI65I74G06OrdinaryHead499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeSubstitution320 (logical logicals)

/-- Each ordinary lookup records the name and the projection actually read. -/
abbrev G06CaptureLookup506 := Nat × Mode

def CaptureAgree506 (a b : Nat → Capture) (queries : List G06CaptureLookup506) : Prop :=
  ∀ q ∈ queries, byMode (a q.1) q.2 = byMode (b q.1) q.2

theorem capture_agree_parts506 {a b : Nat → Capture} {l r : List G06CaptureLookup506}
    (h : CaptureAgree506 a b (l ++ r)) :
    CaptureAgree506 a b l ∧ CaptureAgree506 a b r :=
  ⟨fun q seen => h q (List.mem_append_left _ seen),
   fun q seen => h q (List.mem_append_right _ seen)⟩

mutual
def logicalLookups506 (m : Mode) : Expr → List G06CaptureLookup506
  | .variable n => [(n,m)]
  | .primitive _ es => logicalListLookups506 m es
  | .nominal _ es => logicalListLookups506 .actual es
  | .record _ x y => logicalLookups506 m x ++ logicalLookups506 m y
  | .variant _ x => logicalLookups506 m x
  | .join x y => logicalLookups506 m x ++ logicalLookups506 m y

def logicalListLookups506 (m : Mode) : List Expr → List G06CaptureLookup506
  | [] => []
  | e::es => logicalLookups506 m e ++ logicalListLookups506 m es
end

mutual
theorem original_logical_syntax_depends_on_projected_lookups506
    (a b : Nat → Capture) (m : Mode) (code : Expr)
    (h : CaptureAgree506 a b (logicalLookups506 m code)) :
    logical a m code = logical b m code := by
  cases code with
  | «variable» n =>
    simpa only [logical] using congrArg Expr.variable (h (n,m) (List.mem_singleton_self _))
  | primitive k es =>
    simpa only [logical] using congrArg (Expr.primitive k)
      (original_logical_list_depends_on_projected_lookups506 a b m es h)
  | nominal k es =>
    simpa only [logical] using congrArg (Expr.nominal k)
      (original_logical_list_depends_on_projected_lookups506 a b .actual es h)
  | record k x y =>
    have hs := capture_agree_parts506 h
    simp only [logical,original_logical_syntax_depends_on_projected_lookups506 a b m x hs.1,
      original_logical_syntax_depends_on_projected_lookups506 a b m y hs.2]
  | variant k e =>
    simpa only [logical] using congrArg (Expr.variant k)
      (original_logical_syntax_depends_on_projected_lookups506 a b m e h)
  | join x y =>
    have hs := capture_agree_parts506 h
    simp only [logical,original_logical_syntax_depends_on_projected_lookups506 a b m x hs.1,
      original_logical_syntax_depends_on_projected_lookups506 a b m y hs.2]
termination_by sizeOf code

theorem original_logical_list_depends_on_projected_lookups506
    (a b : Nat → Capture) (m : Mode) (codes : List Expr)
    (h : CaptureAgree506 a b (logicalListLookups506 m codes)) :
    logicals a m codes = logicals b m codes := by
  cases codes with
  | nil => rfl
  | cons e es =>
    have hs := capture_agree_parts506 h
    simp only [logicals,original_logical_syntax_depends_on_projected_lookups506 a b m e hs.1,
      original_logical_list_depends_on_projected_lookups506 a b m es hs.2]
termination_by sizeOf codes
end

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
