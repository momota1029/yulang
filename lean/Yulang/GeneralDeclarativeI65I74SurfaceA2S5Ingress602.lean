import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Head602

/-! Independent ingress fact: an exact S4 preparation determines the
known outer list and its actual call owner, before seat construction. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5

theorem successful_preparation_preserves_its_own_computed_assignment
    {b : ByteArray} {q : Nat} {p : S4.Prepared}
    (ran : S4.prepareOriginal b q = some p) :
    S4.solveAssignment p.scheme S4.bottomParams = some p.leastModel := by
  unfold S4.prepareOriginal at ran
  cases hor : S1.Frame597.recoverLexicalTransfer b with
  | none => simp [hor] at ran
  | some origins =>
    cases hdec : S3.lowerOriginal b with
    | none => simp [hor,hdec] at ran
    | some rows =>
      cases hscheme : S4.lowerOriginal b q with
      | none => simp [hor,hdec,hscheme] at ran
      | some scheme =>
        cases hmodel : S4.solveAssignment scheme S4.bottomParams with
        | none => simp [hor,hdec,hscheme,hmodel] at ran
        | some model =>
          simp [hor,hdec,hscheme,hmodel] at ran
          subst p
          exact hmodel

theorem successful_exact_preparation_exposes_known_list_lower
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    (ran : S4.prepareOriginal b q = some p) (exactPrep : S4.ExactPreparation b f q c p) :
    KnownListLower p q := by
  have owner : p.scheme.originalPrefix.callOwner = q := exactPrep.scheme.prefixExact.1
  have shape := successful_ordinary_solve_has_its_own_item_in_list
    (successful_preparation_preserves_its_own_computed_assignment ran)
  unfold KnownListLower
  simpa only [owner] using shape

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
