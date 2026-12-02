import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoute585

/-! Delimit the executable router, not a global rejection policy.
An absent unique signature or a genuine enum does not enter this
recursive local lane. Neither changes what the old source offers mean. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3

theorem multiple_written_method_roles_do_not_choose_one_to_route
    {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (ca : CallAt f q c) (actual : ExactTape f q c t)
    (unsettled : ∀ i n, ¬ RootRole f c i n) :
    routeWrittenSolvedRoot t = none := by
  obtain ⟨p,st,lp,typed,ls,_⟩ := Lower578.exact_lower_of_source sc ca actual
  have absent : p.call.rootRole = none := by
    cases has : p.call.rootRole with
    | none => rfl
    | some pair =>
      obtain ⟨i,n⟩ := pair
      exact False.elim (unsettled i n ((typed.exactOccurrence.uniqueRootRole i n).mp has))
  simp [routeWrittenSolvedRoot,lp,ls,absent]

theorem a_genuine_written_enum_does_not_run_this_recursive_lane
    {f : File} {q : Nat} {c : Call} {t : Tape} {n tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (actual : ExactTape f q c t)
    (item : c.item.value = .variant n tag) : routeWrittenSolvedRoot t = none := by
  obtain ⟨p,st,lp,_,ls,_⟩ := Lower578.exact_lower_of_source sc ca actual
  have solver := actual_written_enum_cannot_enter_the_recursive_solver sc ca actual item
  cases rr : p.call.rootRole with
  | none => simp [routeWrittenSolvedRoot,lp,ls,rr]
  | some pair =>
    obtain ⟨i,rn⟩ := pair
    simp [routeWrittenSolvedRoot,lp,ls,solver]

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
