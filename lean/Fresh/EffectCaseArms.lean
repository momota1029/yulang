import Fresh.EffectArmSelect

/-! Exhaustive value arms, shared by case and the normal return path
    of catch. Every guard and body is checked, even after a wildcard. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

abbrev Cases (n : Nat) := List (Arm n)

def Scope.next (s : Scope) (a : Arm n) := s.skip a.pat a.guard.isSome

namespace Cases

def rest : Scope → Cases n → Domain
  | s, [] => s.pending
  | s, a :: as => rest (s.next a) as

theorem rest_exact (s : Scope) (as : Cases n) (x : Value) :
    point x ∈ rest s as ↔ point x ∈ s.pending ∧ ∀ a ∈ as, a.Miss x := by
  induction as generalizing s with
  | nil => simp [rest]
  | cons a as ih =>
    simp only [rest,ih,Scope.next,Scope.skip_exact,← Pat.pick_point,Option.map_eq_none_iff,
      List.forall_mem_cons,Arm.Miss,and_assoc]

def Covered (d : Domain) (as : Cases n) :=
  ∀ x, point x ∈ d → ∃ a ∈ as, a.guard = none ∧ ∃ y, a.pat.pick x = some y

theorem coverage (d : Domain) (as : Cases n) : rest (.start d) as = [] ↔ Covered d as := by
  constructor
  · intro empty x mem
    let test (a : Arm n) := !a.guard.isSome && (a.pat.pick x).isSome
    cases found : as.find? test with
    | some a =>
      have yes := List.find?_some found
      simp only [test,Bool.and_eq_true,Bool.not_eq_true',Option.isSome_eq_false_iff,Option.isNone_iff_eq_none,
        Option.isSome_iff_exists] at yes
      exact ⟨a,List.mem_of_find?_eq_some found,yes⟩
    | none =>
      have bad : point x ∈ rest (.start d) as := by
        refine (rest_exact ..).mpr ⟨mem,fun a m => ?_⟩
        have h := List.find?_eq_none.mp found a m
        cases e : a.guard <;> cases f : a.pat.pick x <;> simp_all [test,Arm.Miss]
      rw [empty] at bad
      contradiction
  · intro cov
    cases eq : rest (.start d) as with
    | nil => rfl
    | cons y ys =>
      have m : point (inhabit y) ∈ rest (.start d) as := by rw [eq,realized]; exact .head _
      obtain ⟨mem,miss⟩ := (rest_exact ..).mp m
      obtain ⟨a,ma,h,_,hit⟩ := cov _ mem
      have bad := miss a ma
      simp [Arm.Miss,h,hit] at bad

def run (σ : Store n) (x : Value) : Cases n → Run n
  | [] => .ret none
  | a :: as => a.run σ x (run σ x as)

def infer (Γ : Ctx n) : Scope → Cases n → Option (Summary n)
  | s, [] => if s.pending = [] then some .empty else none
  | s, a :: as => (a.infer Γ s.visible).bind fun b => (infer Γ (s.next a) as).map b.merge

inductive Typing (Γ : Ctx n) : Scope → Cases n → Summary n → Prop where
  | nil {s : Scope} (done : s.pending = []) : Typing Γ s [] .empty
  | cons {s : Scope} {a : Arm n} {as b r} (head : a.Typing Γ s.visible b)
      (tail : Typing Γ (s.next a) as r) : Typing Γ s (a :: as) (b.merge r)

theorem exact (Γ : Ctx n) (s as t) : infer Γ s as = some t ↔ Typing Γ s as t := by
  constructor
  · induction as generalizing s t with
    | nil =>
      rw [infer]
      split
      · intro h; cases h; exact .nil (by assumption)
      · intro h; contradiction
    | cons a as ih =>
      intro h
      obtain ⟨b,m,e⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r,ok,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .cons ((a.exact ..).mp m) (ih _ _ ok)
  · intro ty
    induction ty with
    | nil done => simp [infer,done]
    | cons h _ ih => rw [infer,(Arm.exact ..).mpr h]; simp [ih]

theorem Typing.complete {Γ s t} {as : Cases n} (h : Typing Γ s as t) : rest s as = [] := by
  induction h with
  | nil done => exact done
  | cons _ _ ih => exact ih

theorem Typing.safe {Γ s t σ x} {as : Cases n} (h : Typing Γ s as t)
    (ok : Valid Γ σ) (live : s.Live x) : t.OK (run σ x as) := by
  induction h with
  | nil done =>
    have m := live.2
    rw [done] at m
    contradiction
  | cons head _ ih => exact Arm.safe _ head ok live.member fun miss => ih (live.skip miss)

end Cases
end Fresh.Effect.Branch
