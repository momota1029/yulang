import Fresh.Progress

namespace Fresh.Refine

open Fresh.Small

def initial (e : Raw) : Frame := (List.range e.slots).map I.hole

@[simp] theorem initial_length (e : Raw) : (initial e).length = e.slots := by simp [initial]

theorem initial_read {xs : List Input} {e : Raw} (len : xs.length = e.slots) :
    (initial e).map (I.read (assign xs)) = xs := by
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  simp [initial, I.read, assign, List.getElem?_eq_getElem hi]

theorem pool_count {L : List String} {x n} (h : x ∈ pool L n) : count x ≤ width n := by
  induction n generalizing x with
  | zero =>
    simp [pool] at h
    subst x; exact Nat.le_refl _
  | succ n ih =>
    simp only [pool, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at h
    rcases h with ((rfl | rfl | rfl | rfl) | ⟨_, _, _, ha, rfl⟩) | ⟨_, ha, _, hb, rfl⟩
    all_goals simp only [count, width]
    all_goals try have := ih ha
    all_goals try have := ih hb
    all_goals omega

theorem score_le {L n} {xs : List Input} (sub : xs ⊆ pool L n) :
    score xs ≤ xs.length * width n := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.cons_subset.mp sub
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (pool_count hx) (ih hxs)

theorem width_le (n) : width n ≤ 2 ^ n := by
  suffices width n + 1 = 2 ^ n by omega
  induction n with
  | zero => rfl
  | succ n ih => rw [width, Nat.pow_succ]; omega

/-- This number is used only in proofs. Computing it eagerly would be prohibitive. -/
def exponent (Γ : Env) (e : Raw) :=
  2 * (1 + (Γ.flatMap anchors).length + e.slots * 2 ^ observations Γ e)

def limit (Γ : Env) (e : Raw) := 2 ^ (2 ^ exponent Γ e + e.slots)

theorem bound_le (Γ e) : bound Γ e ≤ 2 ^ exponent Γ e := by
  unfold bound exponent
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 4)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (width_le _)) _

theorem initial_model {Γ e} (sat : (synth Γ e).Satisfiable) :
    ∃ xs, Represents Γ e (initial e) xs ∧ score xs ≤ limit Γ e := by
  obtain ⟨t, ht⟩ := (synth_satisfiable Γ e).mp sat
  obtain ⟨u, hu⟩ := finite_witness ht
  obtain ⟨x, hx, ok⟩ := List.mem_filterMap.mp hu
  obtain ⟨xs, sub, len, eq⟩ := realizable hx
  have same : decorate (assign xs) 0 e = x := by simpa using eq [] []
  refine ⟨xs, ⟨⟨u, by rw [instantiate_eq _ _ _ len, same, ok]⟩, assign xs, initial_read len⟩, ?_⟩
  have le := score_le sub
  rw [len] at le
  apply Nat.le_trans le
  unfold limit
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (2 ^ exponent Γ e))]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (width_le _) (Nat.pow_le_pow_right (by decide) (bound_le _ _)))

/-- The runtime test uses the logarithm of the number of completed passes. -/
def reached (m slots n : Nat) : Bool :=
  n != 0 && slots < n.log2 && m ≤ (n.log2 - slots).log2

theorem reached_iff (m slots n : Nat) :
    reached m slots n = true ↔ 2 ^ (2 ^ m + slots) ≤ n := by
  simp only [reached, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hn, h⟩, hm⟩
    have le := (Nat.le_log2 (Nat.ne_of_gt (Nat.sub_pos_of_lt h))).mp hm
    exact (Nat.le_log2 hn).mp (by omega)
  · intro h
    have hn := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h)
    have hlog := (Nat.le_log2 hn).mpr h
    have pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have h' : slots < n.log2 := by omega
    exact ⟨⟨hn, h'⟩, (Nat.le_log2 (Nat.ne_of_gt (Nat.sub_pos_of_lt h'))).mpr (by omega)⟩

end Fresh.Refine
