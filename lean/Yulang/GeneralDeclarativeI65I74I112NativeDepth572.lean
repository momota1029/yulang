import Yulang.GeneralDeclarativeI65I74I107UnusedPath550

/-! A rank for the finite native-only graph. It neither manufactures
ordinary edges nor reasons about paths containing them. -/
namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds effectiveParameter effectiveVariance effective_false)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

mutual
def nativeDepth572 (registry : Registry) (x : Endpoint Nat) : Nat :=
  match x with
  | .ordinary _ => 0
  | .nominal key args => nativeArgListDepth572 registry (registry[key]?.getD []) args + 1
termination_by sizeOf x
decreasing_by simp_wf; omega

def nativeArgListDepth572 (registry : Registry) (ps : List Parameter) (args : List (Argument Nat)) : Nat :=
  match ps,args with
  | p::ps,a::args => max (nativeArgDepth572 registry p a) (nativeArgListDepth572 registry ps args)
  | _,_ => 0
termination_by sizeOf args
decreasing_by all_goals simp_wf; omega

def nativeArgDepth572 (registry : Registry) (p : Parameter) (arg : Argument Nat) : Nat :=
  if p.kind = .value ∧ p.variance ≠ .unused then
    match arg with
    | .inl (.point a) => nativeDepth572 registry a
    | .inl (.interval a b) => max (nativeDepth572 registry a) (nativeDepth572 registry b)
    | .inr _ => 0
  else 0
termination_by sizeOf arg
decreasing_by all_goals simp_wf; omega
end

private theorem native_depth_at_effective_mode572 (registry : Registry) (inherited : Bool)
    (p : Parameter) (a : Argument Nat) :
    nativeArgDepth572 registry (effectiveParameter inherited p) a = nativeArgDepth572 registry p a := by
  cases inherited
  · rw [effective_false]
  · rcases p with ⟨kind,variance⟩
    cases kind <;> cases variance <;> simp only [effectiveParameter,effectiveVariance]
    all_goals
      rcases a with a|a
      · cases a <;> simp [nativeArgDepth572]
      · simp [nativeArgDepth572]

private theorem depth_of_used_bounds572 {registry : Registry} {p : Parameter}
    (kind : p.kind = .value) (used : p.variance ≠ .unused) (a : Bounds (Endpoint Nat)) :
    nativeArgDepth572 registry p (.inl a) =
      max (nativeDepth572 registry a.lower) (nativeDepth572 registry a.upper) := by
  cases a <;> simp [nativeArgDepth572,kind,used,Bounds.lower,Bounds.upper]

theorem ordinary_or_nominal_subtyping_preserves_active_native_depth572
    {registry : Registry} {m : Assignment550} {c : Bool} {x y : Endpoint Nat}
    (p : ContextDerives registry m c x y) : nativeDepth572 registry x = nativeDepth572 registry y := by
  refine ContextDerives.rec (registry := registry) (assignment := m)
    (motive_1 := fun _ a b _ => nativeDepth572 registry a = nativeDepth572 registry b)
    (motive_2 := fun _ ps args last _ => nativeArgListDepth572 registry ps args = nativeArgListDepth572 registry ps last)
    (motive_3 := fun _ p a b _ => nativeArgDepth572 registry p a = nativeArgDepth572 registry p b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intros; simp [nativeDepth572]
  · intro _ name args last ps reg _ same
    rw [nativeDepth572,nativeDepth572,reg]
    exact congrArg (· + 1) same
  · intros; rfl
  · intro _ p _ a as b bs _ _ h t
    rw [native_depth_at_effective_mode572] at h
    rw [native_depth_at_effective_mode572] at h
    rw [nativeArgListDepth572,nativeArgListDepth572,h,t]
  · intro _ a b _ h
    simpa [nativeArgDepth572] using h
  · intro _ a b _ h
    simpa [nativeArgDepth572] using h.symm
  · intro _ a b _ _ _ _ ha hb cross _
    have e : nativeDepth572 registry a.lower = nativeDepth572 registry b.lower := cross.trans hb.symm
    have f : nativeDepth572 registry a.upper = nativeDepth572 registry b.upper := ha.symm.trans cross
    rw [depth_of_used_bounds572 rfl (by decide),depth_of_used_bounds572 rfl (by decide),e,f]
  · intro _ a b; cases a <;> cases b <;> simp [nativeArgDepth572]
  · intros; first | rfl | simp [nativeArgDepth572]
  · intros; first | rfl | simp [nativeArgDepth572]
  · intros; first | rfl | simp [nativeArgDepth572]
  · intros; first | rfl | simp [nativeArgDepth572]

private theorem depth_at_actual_ordinal_le572 (registry : Registry) {ps : List Parameter}
    {args : List (Argument Nat)} {i : Nat} {p : Parameter} {a : Argument Nat}
    (mode : ps[i]? = some p) (arg : args[i]? = some a) :
    nativeArgDepth572 registry p a ≤ nativeArgListDepth572 registry ps args := by
  induction ps generalizing args i with
  | nil => simp at mode
  | cons head rest ih =>
    cases args with
    | nil => simp at arg
    | cons atHead atRest =>
      cases i with
      | zero =>
        have e := Option.some.inj (show some head = some p from mode)
        have f := Option.some.inj (show some atHead = some a from arg)
        subst head; subst atHead
        rw [nativeArgListDepth572]
        exact Nat.le_max_left _ _
      | succ i =>
        rw [nativeArgListDepth572]
        exact Nat.le_trans (ih (show rest[i]? = some p from mode) (show atRest[i]? = some a from arg)) (Nat.le_max_right _ _)

theorem one_active_original_native_edge_lowers_depth572 {registry : Registry} {x y : Endpoint Nat}
    (edge : ActiveNativeChild registry x y) : nativeDepth572 registry y < nativeDepth572 registry x := by
  cases edge with
  | lower reg mode kind used arg =>
    rw [nativeDepth572,reg]
    have h := depth_at_actual_ordinal_le572 registry mode arg
    rw [depth_of_used_bounds572 kind used] at h
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) h)
  | upper reg mode kind used arg =>
    rw [nativeDepth572,reg]
    have h := depth_at_actual_ordinal_le572 registry mode arg
    rw [depth_of_used_bounds572 kind used] at h
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) h)

theorem native_only_path_has_a_decreasing_depth_for_every_strict_walk572
    {registry : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (noExtra : ∀ a b, ¬ extra a b) {flag : Bool} {x y : Endpoint Nat}
    (path : DeclaredQuotientPath registry m extra flag x y) :
    nativeDepth572 registry y ≤ nativeDepth572 registry x ∧
      (flag = true → nativeDepth572 registry y < nativeDepth572 registry x) := by
  induction path with
  | nil => exact ⟨Nat.le_refl _,by intro h; cases h⟩
  | equiv equal _ ih =>
    rw [ordinary_or_nominal_subtyping_preserves_active_native_depth572 equal.1]
    exact ih
  | structural edge _ ih =>
    have h := edge.elim one_active_original_native_edge_lowers_depth572 (fun h => (noExtra _ _ h).elim)
    have strict := Nat.lt_of_le_of_lt ih.1 h
    exact ⟨Nat.le_of_lt strict,fun _ => strict⟩

theorem no_strict_cycle_in_finite_native_only_graph572 (registry : Registry) (m : Assignment550)
    (x : Endpoint Nat) : ¬ DeclaredStrictReturn registry m (fun _ _ => False) x := by
  intro p
  exact Nat.lt_irrefl _ ((native_only_path_has_a_decreasing_depth_for_every_strict_walk572
    (fun _ _ proof => proof) p).2 rfl)

end Yulang.I107FixedGoals550
