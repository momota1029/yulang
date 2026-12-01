import Yulang.GeneralDeclarativeI65I74GD1FixedGoal557

namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557

open GeneralDeclarationPatterns
open GeneralDeclarativeWitnessDeclaredState357 (Current)

private theorem sumBelow_zero558 (n : Nat) : Roles.sumBelow n (fun _ => 0) = 0 := by
  induction n <;> simp_all [Roles.sumBelow]

mutual
  theorem occurrence_after_subst_term558 (t : Roles.Term) (σ : Roles.Subst)
      (v n : Nat) (h : t.bound ≤ n) :
      (t.subst σ).occurrences v =
        Roles.sumBelow n (fun u => t.occurrences u * (σ u).occurrences v) := by
    cases t with
    | var u =>
      simp only [Roles.Term.bound] at h
      simp only [Roles.Term.subst, Roles.Term.occurrences]
      exact (Roles.sumBelow_single n u (fun i => (σ i).occurrences v) (by omega)).symm
    | app k ts =>
      exact occurrence_after_subst_args558 ts σ v n h

  theorem occurrence_after_subst_args558 (ts : List Roles.Term) (σ : Roles.Subst)
      (v n : Nat) (h : Roles.argsBound ts ≤ n) :
      Roles.argsOccurrences v (Roles.substArgs σ ts) =
        Roles.sumBelow n (fun u => Roles.argsOccurrences u ts * (σ u).occurrences v) := by
    cases ts with
    | nil => simp [Roles.substArgs, Roles.argsOccurrences, sumBelow_zero558]
    | cons t rest =>
      simp only [Roles.argsBound, Nat.max_le] at h
      simp only [Roles.substArgs, Roles.argsOccurrences, Nat.add_mul]
      rw [Roles.sumBelow_add, occurrence_after_subst_term558 t σ v n h.1,
        occurrence_after_subst_args558 rest σ v n h.2]
end

mutual
  theorem written_count_term_after_capture558 {cur : Current}
      (p : Pattern) (w : WrittenTypePattern cur p) (σ : Nat → Pattern) :
      (normalize (p.subst σ)).encode =
        ((normalize p).encode).subst (fun v => (normalize (σ v)).encode) := by
    cases p with
    | var v => rfl
    | app k args =>
      cases w with
      | app actual children =>
        change Roles.Term.app (4*k) (counted (substArgs σ args)) =
          Roles.Term.app (4*k)
            (Roles.substArgs (fun v => (normalize (σ v)).encode) (counted args))
        rw [written_count_args_after_capture558 args children σ]
    | record label payload tail => cases w
    | variant tag payload => cases w
    | join first last => cases w

  theorem written_count_args_after_capture558 {cur : Current}
      (args : List Pattern) (w : WrittenTypeArgs cur args) (σ : Nat → Pattern) :
      counted (substArgs σ args) =
        Roles.substArgs (fun v => (normalize (σ v)).encode) (counted args) := by
    cases args with
    | nil => rfl
    | cons p rest =>
      have hp := w p (List.mem_cons_self)
      have hrest : WrittenTypeArgs cur rest := fun a h => w a (List.mem_cons_of_mem p h)
      change (normalize (p.subst σ)).encode :: counted (substArgs σ rest) =
        ((normalize p).encode).subst (fun v => (normalize (σ v)).encode) ::
          Roles.substArgs (fun v => (normalize (σ v)).encode) (counted rest)
      rw [written_count_term_after_capture558 p hp σ, written_count_args_after_capture558 rest hrest σ]
end

/-- The written app/variable fragment controls the *outside* syntax only.
Even captures containing records, variants, joins or repeated variables
are handled by substituting their entire normalized encodings. -/
theorem smaller_stable_on_written_type_args558 {cur : Current} {head child : List Pattern}
    (wh : WrittenTypeArgs cur head) (wc : WrittenTypeArgs cur child)
    (h : Smaller head child) :
    StableSmaller head child := by
  intro σ
  let enc : Roles.Subst := fun v => (normalize (σ v)).encode
  let n := max (Roles.argsBound (counted child)) (Roles.argsBound (counted head))
  have nchild : Roles.argsBound (counted child) ≤ n := Nat.le_max_left ..
  have nhead : Roles.argsBound (counted head) ≤ n := Nat.le_max_right ..
  unfold Smaller
  rw [written_count_args_after_capture558 head wh σ,
    written_count_args_after_capture558 child wc σ]
  change Roles.argsSize (Roles.substArgs enc (counted child)) <
      Roles.argsSize (Roles.substArgs enc (counted head)) ∧
    ∀ v, Roles.argsOccurrences v (Roles.substArgs enc (counted child)) ≤
      Roles.argsOccurrences v (Roles.substArgs enc (counted head))
  constructor
  · rw [Roles.args_subst_size _ _ n nchild, Roles.args_subst_size _ _ n nhead]
    have hs := Roles.sumBelow_mono n (fun v =>
      Nat.mul_le_mul_right ((enc v).size - 1) (h.2 v))
    have st := h.1
    omega
  · intro v
    rw [occurrence_after_subst_args558 _ _ v n nchild,
      occurrence_after_subst_args558 _ _ v n nhead]
    exact Roles.sumBelow_mono n (fun u =>
      Nat.mul_le_mul_right ((enc u).occurrences v) (h.2 u))

theorem written_type_descent_check_exact558 {cur : Current} (head child : List Pattern)
    (wh : WrittenTypeArgs cur head) (wc : WrittenTypeArgs cur child) :
    checkSmaller head child = true ↔ Smaller head child ∧ StableSmaller head child := by
  rw [checkSmaller_exact]
  exact ⟨fun h => ⟨h, smaller_stable_on_written_type_args558 wh wc h⟩, And.left⟩

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
