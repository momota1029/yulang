import Yulang.GeneralDeclarativeI65I74OrdinaryStructuralClaims506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralNominalExpressionIntervals237 (reads readsMany)
open OpenTail414 (checkGeneralWhereBounds496 check_direct_bound_bool_exact496)

mutual
theorem old_frozen_reads_are_forced_in_the_requested_mode506
    (m : Mode) (e : Expr) (n : Nat) (seen : n ∈ reads e) :
    (n,m) ∈ logicalLookups506 m e := by
  cases e with
  | «variable» key =>
    have h : n=key := List.mem_singleton.mp seen
    subst key
    exact List.mem_cons_self
  | primitive k es => exact old_frozen_reads_many_are_forced_in_the_requested_mode506 m es n seen
  | nominal k es => cases seen
  | record k a b =>
    rcases List.mem_append.mp seen with lhs | rhs
    · exact List.mem_append_left _ (old_frozen_reads_are_forced_in_the_requested_mode506 m a n lhs)
    · exact List.mem_append_right _ (old_frozen_reads_are_forced_in_the_requested_mode506 m b n rhs)
  | variant k e => exact old_frozen_reads_are_forced_in_the_requested_mode506 m e n seen
  | join a b =>
    rcases List.mem_append.mp seen with lhs | rhs
    · exact List.mem_append_left _ (old_frozen_reads_are_forced_in_the_requested_mode506 m a n lhs)
    · exact List.mem_append_right _ (old_frozen_reads_are_forced_in_the_requested_mode506 m b n rhs)
termination_by sizeOf e

theorem old_frozen_reads_many_are_forced_in_the_requested_mode506
    (m : Mode) (es : List Expr) (n : Nat) (seen : n ∈ readsMany es) :
    (n,m) ∈ logicalListLookups506 m es := by
  cases es with
  | nil => cases seen
  | cons a b =>
    rcases List.mem_append.mp seen with lhs | rhs
    · exact List.mem_append_left _ (old_frozen_reads_are_forced_in_the_requested_mode506 m a n lhs)
    · exact List.mem_append_right _ (old_frozen_reads_many_are_forced_in_the_requested_mode506 m b n rhs)
termination_by sizeOf es
end

def ordinaryForcedKeysOnCode506 (code : Expr) : G06CenterWire499 → List G06CaptureLookup506
  | .direct _ => logicalLookups506 .actual code
  | .endpoints _ _ => logicalLookups506 .lower code ++ logicalLookups506 .upper code

def frozenNamesOnCode506 (code : Expr) : G06CenterWire499 → List Nat
  | .direct _ => []
  | .endpoints _ _ => reads code

def recoverOrdinaryHeadClaimsOnCode506 (s : GeneralDeclarativeHead320.State)
    (code : Expr) : G06CenterWire499 → Option (List OrdinaryKeyClaim506)
  | .direct w => recoverEquationClaims506 s .actual code w
  | .endpoints l h => do
    let low ← recoverEquationClaims506 s .lower code l
    let high ← recoverEquationClaims506 s .upper code h
    pure (low++high)

theorem every_frozen_name_has_forced_lower_and_upper_keys506
    (code : Expr) (w : G06CenterWire499) (n : Nat) (seen : n ∈ frozenNamesOnCode506 code w) :
    (n,.lower) ∈ ordinaryForcedKeysOnCode506 code w ∧
      (n,.upper) ∈ ordinaryForcedKeysOnCode506 code w := by
  cases w with
  | direct w => cases seen
  | endpoints low high =>
    exact ⟨List.mem_append_left _ (old_frozen_reads_are_forced_in_the_requested_mode506 .lower code n seen),
      List.mem_append_right _ (old_frozen_reads_are_forced_in_the_requested_mode506 .upper code n seen)⟩

/-- Frozen checks only require mutual old bounds. With no forced center,
the lower key can act as center using reflexivity and the old transitive bounds. -/
theorem old_frozen_argument_remains_valid_with_lower_as_center506
    (s : GeneralDeclarativeHead320.State) (x : Capture)
    (yes : checkG06FrozenArgument499 s x = true) :
    checkG06FrozenArgument499 s ⟨x.lower,x.lower,x.upper⟩ = true := by
  simp only [checkG06FrozenArgument499,checkGeneralWhereBounds496,Bool.and_eq_true_iff,
    check_direct_bound_bool_exact496] at yes ⊢
  exact ⟨⟨.refl _,.trans yes.1.1 yes.1.2⟩,⟨.refl _,.trans yes.2.2 yes.2.1⟩⟩

/-- Once the exact original translation is fixed, recover literal keys for
every forced projection and keep the tests which constrain unfixed centers. -/
theorem accepted_ordinary_head_recovers_all_forced_keys_and_frozen_bounds506
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (c : Nat → Capture) (a : Capture) (p : Pattern) (w : G06CenterWire499) (code : Expr)
    (tr : translate cat interp p = some code)
    (yes : checkG06OrdinaryHead499 s cat interp c a p w = true) :
    recoverOrdinaryHeadClaimsOnCode506 s code w = some
      ((ordinaryForcedKeysOnCode506 code w).map (fun q => (q,byMode (c q.1) q.2))) ∧
      ∀ n ∈ frozenNamesOnCode506 code w, checkG06FrozenArgument499 s (c n) = true := by
  cases w with
  | direct w =>
    simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes
    have eq := accepted_original_equation_recovers_all_literal_keys506 s c .actual a.center code w yes.2
    exact ⟨eq.2,fun _ no => by cases no⟩
  | endpoints low high =>
    simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes
    have v := accepted_original_equation_recovers_all_literal_keys506 s c .lower a.lower code low yes.2.2.1
    have u := accepted_original_equation_recovers_all_literal_keys506 s c .upper a.upper code high yes.2.2.2
    have frozen : ∀ n ∈ reads code, checkG06FrozenArgument499 s (c n) = true :=
      List.all_eq_true.mp yes.2.1
    refine ⟨?_,frozen⟩
    simp only [recoverOrdinaryHeadClaimsOnCode506,ordinaryForcedKeysOnCode506,v.2,u.2,
      List.map_append,Bind.bind,Option.bind_some,Option.pure_def]

theorem ordinary_head_acceptance_is_preserved_by_forced_keys_and_frozen_checks506
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (c d : Nat → Capture) (a : Capture) (p : Pattern) (w : G06CenterWire499) (code : Expr)
    (tr : translate cat interp p = some code)
    (yes : checkG06OrdinaryHead499 s cat interp c a p w = true)
    (matchKeys : CaptureAgree506 c d (ordinaryForcedKeysOnCode506 code w))
    (freeze : ∀ n ∈ frozenNamesOnCode506 code w, checkG06FrozenArgument499 s (d n) = true) :
    checkG06OrdinaryHead499 s cat interp d a p w = true := by
  cases w with
  | direct w =>
    simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes ⊢
    have h := accepted_original_equation_recovers_all_literal_keys506 s c .actual a.center code w yes.2
    have eqKeys : CaptureAgree506 c d (equationLookups506 .actual code w) := by
      rw [h.1]; exact matchKeys
    exact ⟨yes.1,(original_equation_check_depends_on_fixed_wire_projection506
      s c d .actual a.center code w eqKeys).symm.trans yes.2⟩
  | endpoints low high =>
    simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes ⊢
    have split := capture_agree_parts506 matchKeys
    have l := accepted_original_equation_recovers_all_literal_keys506 s c .lower a.lower code low yes.2.2.1
    have u := accepted_original_equation_recovers_all_literal_keys506 s c .upper a.upper code high yes.2.2.2
    have agreesL : CaptureAgree506 c d (equationLookups506 .lower code low) := by rw [l.1]; exact split.1
    have agreesU : CaptureAgree506 c d (equationLookups506 .upper code high) := by rw [u.1]; exact split.2
    exact ⟨yes.1,List.all_eq_true.mpr freeze,
      (original_equation_check_depends_on_fixed_wire_projection506 _ c d _ _ _ _ agreesL).symm.trans yes.2.2.1,
      (original_equation_check_depends_on_fixed_wire_projection506 _ c d _ _ _ _ agreesU).symm.trans yes.2.2.2⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
