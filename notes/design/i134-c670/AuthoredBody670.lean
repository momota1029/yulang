import ArgSite669
import OperationProjection667

namespace Dots.I134.C670
open Dots.I137.C669 Dots.I137.C667.Mask Dots.I134.C667 Yulang.Effects

inductive Body where
  | pureTrue
  | direct0 (family operation : Bytes)
  deriving DecidableEq, Repr

def bodySyntax (raw : Bytes) (b : Body) : Prop :=
  match b with
  | .pureTrue => raw = [116,114,117,101]
  | .direct0 f op => AtomPrefix raw (.qualified f op) [40,41]

def readBareBody (raw : Bytes) : Option Body :=
  if raw = [116,114,117,101] then some .pureTrue else
  match readAtom raw with
  | some (.qualified f op,[40,41]) => some (.direct0 f op)
  | _ => none

theorem bare_body_exact (raw : Bytes) (b : Body) :
    readBareBody raw = some b ↔ bodySyntax raw b := by
  constructor
  · intro read
    unfold readBareBody at read
    split at read
    · rename_i pure
      cases read
      exact pure
    · split at read
      · rename_i _ family op got
        cases read
        exact (atom_prefix_exact _ _ _).mp got
      · contradiction
  · cases b with
    | pureTrue =>
      intro e
      simp [bodySyntax] at e
      simp [readBareBody,e]
    | direct0 f op =>
      intro p
      have e := (atom_prefix_exact _ _ _).mpr p
      have no : raw ≠ [116,114,117,101] := by
        intro equal
        rw [equal] at e
        have nope : readAtom [116,114,117,101] = some (.bare [116,114,117,101],[]) := by cbv
        rw [nope] at e
        cases (Prod.mk.inj (Option.some.inj e)).1
      simp [readBareBody,no,e]

theorem qualified_body_has_both_verbatim_names (raw f op : Bytes)
    (h : bodySyntax raw (.direct0 f op)) : raw = f ++ [58,58] ++ op ++ [40,41] := by
  change AtomPrefix raw (.qualified f op) [40,41] at h
  cases h with
  | qualified l r =>
    have g := l.1
    rw [r.1] at g
    simpa [List.append_assoc] using g

def builtOperation (f op : Bytes) : Occurrence (OperationKey Bytes Bytes Unit) :=
  ⟨⟨f,op,[]⟩,[]⟩

def bodyRow : Body → Row (OperationKey Bytes Bytes Unit)
  | .pureTrue => []
  | .direct0 f op => [builtOperation f op]

def fromOriginal (raw : Bytes) (span : Range) : Option Body :=
  if span.lo < span.hi ∧ span.hi ≤ raw.length then
    readBareBody (originalSlice raw span)
  else none

def BodyOriginWritten (raw : Bytes) (span : Range) (result : Body) : Prop :=
  span.lo < span.hi ∧ span.hi ≤ raw.length ∧ bodySyntax (originalSlice raw span) result

theorem body_origin_exact (raw : Bytes) (span : Range) (b : Body) :
    fromOriginal raw span = some b ↔ BodyOriginWritten raw span b := by
  by_cases good : span.lo < span.hi ∧ span.hi ≤ raw.length
  · simp [fromOriginal,BodyOriginWritten,good,bare_body_exact]
  · simp [fromOriginal,BodyOriginWritten,good,← and_assoc]

theorem direct_source_cannot_default_to_pure (raw : Bytes) (span : Range) (f op : Bytes)
    (written : BodyOriginWritten raw span (.direct0 f op)) :
    fromOriginal raw span ≠ some .pureTrue ∧
    bodyRow (.direct0 f op) = [builtOperation f op] := by
  have e := (body_origin_exact _ _ _).mpr written
  simp [e,bodyRow]

theorem displayed_family_can_forget_the_exact_operation_in_authored_zero_arg_bodies
    (f op other : Bytes) (neq : op ≠ other) :
    familyRow (bodyRow (.direct0 f op)) = familyRow (bodyRow (.direct0 f other)) ∧
      bodyRow (.direct0 f op) ≠ bodyRow (.direct0 f other) := by
  simp [familyRow,familyOccurrence,bodyRow,builtOperation,OperationKey.toEffectKey,neq]

theorem middle_original_slice (before chosen after : Bytes) :
    originalSlice (before++chosen++after) ⟨before.length,before.length+chosen.length⟩ = chosen := by
  simp [originalSlice,List.append_assoc]

theorem exact_names_are_at_the_original_family_and_operation_byte_windows (raw : Bytes)
    (span : Range) (f op : Bytes) (h : BodyOriginWritten raw span (.direct0 f op)) :
    originalSlice raw ⟨span.lo,span.lo+f.length⟩ = f ∧
    originalSlice raw ⟨span.lo+f.length+2,span.lo+f.length+2+op.length⟩ = op := by
  obtain ⟨bounded,high,body⟩ := h
  have capture := qualified_body_has_both_verbatim_names _ _ _ body
  let pre := raw.take span.lo
  let post := (raw.drop span.lo).drop (span.hi - span.lo)
  have eq : raw = pre++(f++[58,58]++op++[40,41])++post := by
    have c₀ := List.take_append_drop span.lo raw
    have c₁ := List.take_append_drop (span.hi - span.lo) (raw.drop span.lo)
    change originalSlice raw span ++ post = raw.drop span.lo at c₁
    rw [capture] at c₁
    simpa [pre,← c₁,List.append_assoc] using c₀.symm
  have cut : pre.length = span.lo := by
    simp [pre,List.length_take, Nat.min_eq_left (show span.lo ≤ raw.length by omega)]
  have h₁ := middle_original_slice pre f ([58,58]++op++[40,41]++post)
  have h₂ := middle_original_slice (pre++f++[58,58]) op ([40,41]++post)
  rw [cut] at h₁
  have pre2 : (pre++f++[58,58]).length = span.lo+f.length+2 := by
    simp [cut,Nat.add_assoc]
  rw [pre2] at h₂
  constructor
  · rw [eq]
    simpa only [List.append_assoc] using h₁
  · rw [eq]
    simpa only [List.append_assoc] using h₂

def checkKnownBody (raw : Bytes) (span : Range) (declared : List (OperationKey Bytes Bytes Unit))
    (proposal : Body) : Bool :=
  (fromOriginal raw span == some proposal) &&
    (bodyRow proposal).all (fun r => declared.contains r.key)

theorem body_and_exact_known_operation_check (raw : Bytes) (span : Range)
    (declared : List (OperationKey Bytes Bytes Unit)) (proposal : Body) :
    checkKnownBody raw span declared proposal = true ↔
      BodyOriginWritten raw span proposal ∧ ∀ r ∈ bodyRow proposal, r.key ∈ declared := by
  simp [checkKnownBody,body_origin_exact,List.all_eq_true]

theorem same_family_different_declared_operation_cannot_authorize_a_source_call
    (raw : Bytes) (span : Range) (f op other : Bytes) (notSame : op ≠ other) :
    checkKnownBody raw span [(builtOperation f other).key] (.direct0 f op) = false := by
  apply Bool.eq_false_iff.mpr
  intro accept
  have h := (body_and_exact_known_operation_check _ _ _ _).mp accept
  have member := h.2 (builtOperation f op) (by simp [bodyRow])
  simp [builtOperation,notSame] at member

#print axioms bare_body_exact
#print axioms qualified_body_has_both_verbatim_names
#print axioms body_origin_exact
#print axioms direct_source_cannot_default_to_pure
#print axioms displayed_family_can_forget_the_exact_operation_in_authored_zero_arg_bodies
#print axioms middle_original_slice
#print axioms exact_names_are_at_the_original_family_and_operation_byte_windows
#print axioms body_and_exact_known_operation_check
#print axioms same_family_different_declared_operation_cannot_authorize_a_source_call
end Dots.I134.C670
