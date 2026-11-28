import Yulang.GeneralDeclarativeI65I74G06Goal498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarationPatterns (Pattern normalize)

mutual
def checkOpenBinder498 (b : Nat) : Pattern → Bool
  | .var _ => false
  | .app _ args => checkOpenArgs498 b args
  | .record _ field rest =>
      decide (rest = .var b) || checkOpenBinder498 b field || checkOpenBinder498 b rest
  | .variant _ x => checkOpenBinder498 b x
  | .join a c => checkOpenBinder498 b a || checkOpenBinder498 b c

def checkOpenArgs498 (b : Nat) : List Pattern → Bool
  | [] => false
  | x :: xs => checkOpenBinder498 b x || checkOpenArgs498 b xs
end

private theorem open_binder_record_dichotomy498 (l b : Nat) (field rest : Pattern) :
    OpenBinder498 (.record l field rest) b ↔
      (rest = .var b ∨ OpenBinder498 field b) ∨ OpenBinder498 rest b := by
  constructor
  · intro found
    cases found with
    | tail => exact .inl (.inl rfl)
    | field h => exact .inl (.inr h)
    | rest h => exact .inr h
  · rintro ((rfl|h)|h)
    · exact .tail
    · exact .field h
    · exact .rest h

private theorem open_binder_join_dichotomy498 (b : Nat) (x y : Pattern) :
    OpenBinder498 (.join x y) b ↔ OpenBinder498 x b ∨ OpenBinder498 y b := by
  constructor
  · intro found
    cases found with
    | joinLeft yes => exact .inl yes
    | joinRight yes => exact .inr yes
  · intro h
    exact h.elim OpenBinder498.joinLeft OpenBinder498.joinRight

mutual
theorem check_open_binder_exact498 (b : Nat) : (p : Pattern) →
    checkOpenBinder498 b p = true ↔ OpenBinder498 p b
  | .var _ => by
    simp only [checkOpenBinder498,Bool.false_eq_true,false_iff]
    intro bad
    cases bad
  | .app name args => by
    rw [checkOpenBinder498,check_open_args_exact498]
    constructor
    · rintro ⟨_,mem,h⟩
      exact .app mem h
    · intro h
      cases h with
      | app mem yes => exact ⟨_,mem,yes⟩
  | .record l f r => by
    simp only [checkOpenBinder498,Bool.or_eq_true,decide_eq_true_eq,
      check_open_binder_exact498 b f,check_open_binder_exact498 b r]
    exact (open_binder_record_dichotomy498 l b f r).symm
  | .variant tag x => by
    rw [checkOpenBinder498,check_open_binder_exact498]
    constructor
    · exact OpenBinder498.variant
    · intro h
      cases h with
      | variant yes => exact yes
  | .join x y => by
    simp only [checkOpenBinder498,Bool.or_eq_true,check_open_binder_exact498 b x,
      check_open_binder_exact498 b y]
    exact (open_binder_join_dichotomy498 b x y).symm

theorem check_open_args_exact498 (b : Nat) : (ps : List Pattern) →
    checkOpenArgs498 b ps = true ↔ ∃ x ∈ ps, OpenBinder498 x b
  | [] => by simp [checkOpenArgs498]
  | x :: xs => by
    rw [checkOpenArgs498,Bool.or_eq_true,check_open_binder_exact498,check_open_args_exact498]
    constructor
    · rintro (head|⟨a,mem,tail⟩)
      · exact ⟨x,List.mem_cons_self,head⟩
      · exact ⟨a,List.mem_cons_of_mem _ mem,tail⟩
    · rintro ⟨a,mem,proof⟩
      rcases List.mem_cons.mp mem with rfl|inside
      · exact .inl proof
      · exact .inr ⟨_,inside,proof⟩
end

def checkNormalizedWhereOpenUse498 (head argument : Pattern) (binder : Nat) : Bool :=
  checkOpenBinder498 binder (normalize head) && decide (binder ∈ (normalize argument).variables)

theorem check_normalized_open_where_use_exact498 (head argument : Pattern) (binder : Nat) :
    checkNormalizedWhereOpenUse498 head argument binder = true ↔
      OpenBinder498 (normalize head) binder ∧ binder ∈ (normalize argument).variables := by
  simp [checkNormalizedWhereOpenUse498,check_open_binder_exact498]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
