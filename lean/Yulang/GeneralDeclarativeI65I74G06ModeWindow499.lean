import Yulang.GeneralDeclarativeI65I74G06DeclaredComparison499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (Origin ModeWindow)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)

def checkG06ModeWindow499 (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern)
    (i j : Nat) : Bool :=
  match readG06NativeSourcePair499 s a p i j with
  | none => false
  | some (l,h) =>
    checkG06DeclaredComparison499 s.current.environment s.current.ordinary s.modes false l.endpoint h.endpoint

theorem checked_g06_declared_window_stays_at_the_two_indexed_origins499
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) (i j : Nat)
    (yes : checkG06ModeWindow499 s a p i j = true) :
    ∃ w : ModeWindow s a p, readG06NativeSourcePair499 s a p i j = some (w.lower,w.upper) := by
  cases chosen : readG06NativeSourcePair499 s a p i j with
  | none => simp [checkG06ModeWindow499,chosen] at yes
  | some data =>
    rcases data with ⟨l,h⟩
    have actual := (indexed_g06_native_pair_replays_only_the_two_actual_source_endpoints499 s a p l h).mp
      ⟨i,j,chosen⟩
    obtain ⟨atL,atH,lo,hi,key,args,first,last,head,lh,hh⟩ := actual
    obtain ⟨compare⟩ := (original_g06_declared_comparison_iff_sparse_compiler_membership499
      s.current.environment s.current.ordinary s.modes false l.endpoint h.endpoint).mp
        (by simpa [checkG06ModeWindow499,chosen] using yes)
    let w : ModeWindow s a p :=
      ⟨l,h,lo,hi,atL,atH,key,args,head,first,last,lh,hh,compare⟩
    exact ⟨w,rfl⟩

theorem every_original_g06_mode_window_has_exact_indexed_replay499
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern}
    (w : ModeWindow s a p) :
    ∃ i j, readG06NativeSourcePair499 s a p i j = some (w.lower,w.upper) ∧
      checkG06ModeWindow499 s a p i j = true := by
  obtain ⟨i,j,chosen⟩ := declared_g06_window_has_exact_source_pair_indices499 w
  have accepted := (original_g06_declared_comparison_iff_sparse_compiler_membership499
    s.current.environment s.current.ordinary s.modes false w.lower.endpoint w.upper.endpoint).mpr
      ⟨w.modeRead⟩
  exact ⟨i,j,chosen,by simp [checkG06ModeWindow499,chosen,accepted]⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
