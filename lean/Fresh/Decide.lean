import Fresh.Limit
import Fresh.Cycle

namespace Fresh.Refine

/-- A finite allowance controls only the optional diagnostic probe.
    The full procedure terminates by the small-model bound. -/
def drive (check : Frame → Check T) (m slots : Nat) (quota : Option Nat) (p : Frame) (n : Nat) :
    Option Bool :=
  if quota.any (fun q => n ≥ q) then none else
    match check p with
    | .ok _ => some true
    | .error .clash => some false
    | .error (.need i s) =>
      if reached m slots n then some false
      else drive check m slots quota (next p i s) (n+1)
termination_by 2 ^ (2 ^ m + slots) - n
decreasing_by
  rename_i h
  rw [reached_iff] at h
  omega

def Invariant (Γ : Env) (e : Raw) (p : Frame) (n : Nat) :=
  p.length = e.slots ∧ ((synth Γ e).Satisfiable →
    ∃ xs, Represents Γ e p xs ∧ score xs ≤ limit Γ e ∧ n ≤ weight p)

variable {Γ : Env} {e : Raw} {p : Frame} {n i : Nat} {s : Shape}

theorem Invariant.step (inv : Invariant Γ e p n) (err : run Γ e p = .error (.need i s)) :
    Invariant Γ e (next p i s) (n+1) := by
  refine ⟨by simp [next, inv.1], fun sat => ?_⟩
  obtain ⟨xs, rep, bound, le⟩ := inv.2 sat
  have h := advance inv.1 err rep
  exact ⟨xs, h.1, bound, Nat.lt_of_le_of_lt le h.2⟩

theorem Invariant.within (inv : Invariant Γ e p n) (sat : (synth Γ e).Satisfiable) :
    n ≤ limit Γ e := by
  obtain ⟨_, ⟨_, σ, rfl⟩, bound, le⟩ := inv.2 sat
  exact Nat.le_trans le (Nat.le_trans (weight_le p σ) bound)

def Correct (Γ : Env) (e : Raw) (quota : Option Nat) : Option Bool → Prop
  | none => quota ≠ none
  | some b => b = true ↔ (synth Γ e).Satisfiable

theorem drive_ok {p n} (quota) (inv : Invariant Γ e p n) :
    Correct Γ e quota (drive (run Γ e) (exponent Γ e) e.slots quota p n) := by
  rw [drive]
  split
  · rename_i h
    intro no
    rw [no] at h
    contradiction
  split
  · rename_i t he
    have ok := (run_ok Γ e p inv.1).base
    rw [he] at ok
    have hh : (synth Γ e).instantiate (p.map (I.read blank)) = some (t.read blank) := ok
    exact ⟨fun _ => (synth_satisfiable _ _).mpr ⟨_, synth_sound hh⟩, fun _ => rfl⟩
  · rename_i he
    refine ⟨by intro h; contradiction, fun sat => ?_⟩
    obtain ⟨xs, rep, _⟩ := inv.2 sat
    obtain ⟨σ, eq⟩ := rep.2
    exact False.elim (necessary inv.1 he rep eq)
  · rename_i i s he
    have more := inv.step he
    split
    · rename_i stop
      refine ⟨by intro h; contradiction, fun sat => ?_⟩
      have low : limit Γ e ≤ n := (reached_iff _ _ _).mp stop
      exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (more.within sat) low))
    · exact drive_ok quota more
termination_by limit Γ e - n
decreasing_by
  rename_i h
  rw [reached_iff] at h
  unfold limit
  omega

/-- A contradiction in the implication graph needs no refinement pass. -/
def checked (Γ : Env) (e : Raw) (cs : List Constraint) (quota : Option Nat) :=
  if Cycle.conflict cs then some false
  else drive (prepare Γ e) (exponent Γ e) e.slots quota (initial e) 0

def decideWith (Γ : Env) (e : Raw) (quota : Option Nat) :=
  checked Γ e (synth Γ e).output.constraints quota

theorem decideWith_ok (Γ e quota) : Correct Γ e quota (decideWith Γ e quota) := by
  rw [decideWith, checked]
  split
  · rename_i bad
    refine ⟨by intro h; contradiction, fun sat => ?_⟩
    rw [Cycle.no_conflict sat] at bad
    contradiction
  rw [prepare_ok]
  apply drive_ok
  refine ⟨initial_length _, fun sat => ?_⟩
  obtain ⟨xs, h, le⟩ := initial_model sat
  exact ⟨xs, h, le, Nat.zero_le _⟩

end Fresh.Refine
