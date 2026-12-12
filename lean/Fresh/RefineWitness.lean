import Fresh.Limit

/-!
Return the actual assignment from refinement. A pass can combine many
obligations, provided every failure forces the reported shape in every
model represented by the current frame.
-/
namespace Fresh.Refine

inductive Result (α : Type) where
  | found (answer : α)
  | rejected
  | pending

structure Tests (r : Check Unit) (P : Assignment → Prop) : Prop where
  ok : r = .ok () → P blank
  err : ∀ e, r = .error e → ∀ σ, P σ → e.required σ

theorem Tests.andThen {r s P Q} (x : Tests r P) (y : Tests s Q) :
    Tests (r.bind fun _ => s) (fun σ => P σ ∧ Q σ) := by
  cases r with
  | error e => exact ⟨by intro no; contradiction, fun e h σ p => x.err e h σ p.1⟩
  | ok u => exact ⟨fun h => ⟨x.ok rfl, y.ok h⟩, fun e h σ p => y.err e h σ p.2⟩

theorem Checks.tests {r b} (h : Checks r b) : Tests r (fun σ => b σ = true) := by
  constructor
  · intro ok
    apply (ensure_ok _ ()).mp
    rw [h.base, ok]
    rfl
  · intro e err σ eq
    have req := h.necessary σ () ((ensure_ok _ ()).mpr eq)
    rw [err] at req
    exact req

/-- The optional quota is only for a diagnostic probe. The full decision
    uses the proven small-model bound, tested via logarithms. -/
def seek (test : Frame → Check Unit) (m slots : Nat) (quota : Option Nat)
    (p : Frame) (n : Nat) : Result (List Input) :=
  if quota.any (fun q => n ≥ q) then .pending else
  match test p with
  | .ok _ => .found (p.map (I.read blank))
  | .error .clash => .rejected
  | .error (.need i s) =>
    if reached m slots n then .rejected
    else seek test m slots quota (next p i s) (n+1)
termination_by 2 ^ (2 ^ m + slots) - n
decreasing_by
  rename_i h
  rw [reached_iff] at h
  omega

def Verdict (P : List Input → Prop) (quota : Option Nat) : Result (List Input) → Prop
  | .pending => quota ≠ none
  | .rejected => ¬ ∃ xs, P xs
  | .found xs => P xs

variable {P : List Input → Prop} {test : Frame → Check Unit}

def Preserves (P : List Input → Prop) (m slots : Nat) (p : Frame) (n : Nat) :=
  (∃ xs, P xs) → ∃ σ, P (p.map (I.read σ)) ∧
    score (p.map (I.read σ)) ≤ 2 ^ (2 ^ m + slots) ∧ n ≤ weight p

private theorem seek_ok (spec : ∀ p, Tests (test p) (fun σ => P (p.map (I.read σ))))
    {m slots p n} (quota : Option Nat) (inv : Preserves P m slots p n) :
    Verdict P quota (seek test m slots quota p n) := by
  rw [seek]
  split
  · rename_i h
    intro no
    rw [no] at h
    contradiction
  split
  · rename_i _ h
    exact (spec p).ok h
  · rename_i h
    intro sat
    obtain ⟨σ,yes,_⟩ := inv sat
    exact (spec p).err _ h σ yes
  · rename_i i s h
    have step : Preserves P m slots (next p i s) (n+1) := by
      intro sat
      obtain ⟨σ,yes,le,lo⟩ := inv sat
      have req : s.matches (σ i) := (spec p).err _ h σ yes
      refine ⟨extend σ i, by rwa [next_read req], by rwa [next_read req], ?_⟩
      obtain ⟨grow,same⟩ := growth p i s σ
      apply Nat.lt_of_le_of_lt lo
      apply Nat.lt_of_le_of_ne grow
      intro eq
      have no : s.matches (forget σ i i) :=
        (spec p).err _ h (forget σ i) (by rwa [same eq])
      cases s <;> simp [Shape.matches, forget] at no
    split
    · rename_i stop
      intro sat
      obtain ⟨σ,_,le,lo⟩ := step sat
      exact Nat.not_succ_le_self n (Nat.le_trans lo (Nat.le_trans (weight_le _ σ)
        (Nat.le_trans le ((reached_iff _ _ _).mp stop))))
    · exact seek_ok spec quota step
termination_by 2 ^ (2 ^ m + slots) - n
decreasing_by
  rename_i h
  rw [reached_iff] at h
  omega

def findModel (test : Frame → Check Unit) (m slots : Nat) (quota : Option Nat) :=
  seek test m slots quota ((List.range slots).map I.hole) 0

theorem findModel_ok {m slots}
    (spec : ∀ p, Tests (test p) (fun σ => P (p.map (I.read σ))))
    (small : (∃ xs, P xs) →
      ∃ xs, P xs ∧ xs.length = slots ∧ score xs ≤ 2 ^ (2 ^ m + slots))
    (quota) : Verdict P quota (findModel test m slots quota) := by
  apply seek_ok spec
  intro sat
  obtain ⟨xs,h,len,le⟩ := small sat
  have eq : ((List.range slots).map I.hole).map (I.read (assign xs)) = xs := by
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    simp [I.read, assign, List.getElem?_eq_getElem hi]
  exact ⟨assign xs, by rwa [eq], by rwa [eq], Nat.zero_le _⟩

end Fresh.Refine
