import Fresh.Bound

namespace Fresh

open Small

/-- Necessary constructor at the root of one parameter, if directly visible. -/
def requiredHead : Constraint → Option (Nat × Input)
  | .boolean (.param i) => some (i, .atom .bool)
  | .callable (.param i) _ => some (i, .arr .any .any)
  | .has k (.param i) => some (i, .field k .any)
  | _ => none

theorem required_correct {σ c i a} (h : Constraint.check σ c = true)
    (r : requiredHead c = some (i, a)) : head (σ i) = a := by
  unfold requiredHead at r
  split at r <;> simp at r
  all_goals
    obtain ⟨rfl, rfl⟩ := r
    simp only [Constraint.check, Symbolic.eval] at h
  · rename_i j
    cases he : σ j <;> simp [he, Input.ty, accepts, head] at h ⊢
    exact h
  · rename_i j _
    cases he : σ j <;> simp [he, Input.ty, accepts, head] at h ⊢
  · rename_i j
    cases he : σ j <;> simp [he, Input.ty, accepts, head] at h ⊢
    exact h.1

def blocked : Constraint → Bool
  | .impossible => true
  | .boolean (.ground t) => !(accepts t (.atom .bool))
  | .has l (.ground t) => !(accepts t (.field l .any))
  | .callable (.ground (.atom _)) _ => true
  | .callable (.ground .top) _ => true
  | _ => false

theorem not_blocked {σ c} (ok : Constraint.check σ c = true) : blocked c = false := by
  unfold blocked
  split <;> simp_all [Constraint.check, Symbolic.eval, accepts]

def consistent (cs : List Constraint) : Bool :=
  (cs.all fun c => !(blocked c)) &&
    (cs.filterMap requiredHead).all fun x =>
      (cs.filterMap requiredHead).all fun y => decide (x.1 = y.1 → x.2 = y.2)

theorem consistent_of_solution {s : Scheme} (sat : s.Satisfiable) :
    consistent s.output.constraints = true := by
  obtain ⟨xs, _, h⟩ := sat
  have key : ∀ p ∈ s.output.constraints.filterMap requiredHead, head (assign xs p.1) = p.2 := by
    rintro ⟨i, a⟩ hm
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hm
    exact required_correct (List.all_eq_true.mp h c hc) eq
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr fun c hc => by simp [not_blocked (List.all_eq_true.mp h c hc)]
  · apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    apply decide_eq_true
    intro he
    rw [← key x hx, ← key y hy, he]

def tryTypes (p : List Input) (Γ : Env) (e : Raw) : Bool :=
  !(search p Γ e).isEmpty

theorem tryTypes_exact (p Γ e) : tryTypes p Γ e = true ↔ ∃ u, u ∈ search p Γ e := by
  unfold tryTypes
  cases search p Γ e with
  | nil => simp
  | cons u us => exact ⟨fun _ => ⟨u, by simp⟩, fun _ => rfl⟩

theorem tryTypes_sound {p Γ e} (h : tryTypes p Γ e = true) : (synth Γ e).Satisfiable := by
  obtain ⟨u, hu⟩ := (tryTypes_exact _ _ _).mp h
  exact (synth_satisfiable _ _).mpr ⟨u, search_sound hu (fun _ _ => trivial)⟩

theorem exhaustive_exact (Γ e) :
    tryTypes (candidates Γ e) Γ e = true ↔ (synth Γ e).Satisfiable := by
  refine ⟨tryTypes_sound, fun h => ?_⟩
  obtain ⟨_, ht⟩ := (synth_satisfiable _ _).mp h
  exact (tryTypes_exact _ _ _).mpr (finite_witness ht)

def hints (s : Scheme) : List Input :=
  .any :: ((s.output.constraints.filterMap requiredHead).map Prod.snd ++
    [.atom .bool, .atom .int, .atom .str, .arr .any .any])

def guess (s : Scheme) : List Input :=
  let req := s.output.constraints.filterMap requiredHead
  (List.range s.arity).map fun i =>
    match req.find? (fun pair => pair.1 == i) with
    | some (_, a) => a
    | none => .any

def passes (s : Scheme) (xs : List Input) : Bool :=
  decide (xs.length = s.arity) && s.output.constraints.all (Constraint.check (assign xs))

theorem passes_sound {s xs} (h : passes s xs = true) : s.Satisfiable := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨xs, h⟩

namespace Reference

/-- A bounded shortcut. No negative decision follows from exhausting hints. -/
def probe (Γ : Env) (e : Raw) : Option Bool :=
  let s := synth Γ e
  if !consistent s.output.constraints then some false
  else if passes s (guess s) then some true
  else if s.arity == 0 then some false
  else if (hints s).length ^ s.arity ≤ 4096 && tryTypes (hints s) Γ e then some true
  else none

theorem probe_correct {Γ e b} (eq : probe Γ e = some b) :
    b = true ↔ (synth Γ e).Satisfiable := by
  unfold probe at eq
  dsimp only at eq
  split at eq
  · rename_i h
    cases eq
    exact ⟨by intro hfalse; contradiction, fun sat => by simp [consistent_of_solution sat] at h⟩
  split at eq
  · rename_i h
    cases eq
    exact ⟨fun _ => passes_sound h, fun _ => rfl⟩
  rename_i miss
  split at eq
  · rename_i zero
    cases eq
    refine ⟨by intro hfalse; contradiction, fun sat => ?_⟩
    obtain ⟨xs, len, ok⟩ := sat
    rw [beq_iff_eq] at zero
    rw [zero, List.length_eq_zero_iff] at len
    subst xs
    exact False.elim (miss (by simp [passes, guess, zero, ok]))
  split at eq
  · rename_i h
    cases eq
    exact ⟨fun _ => tryTypes_sound (Bool.and_eq_true_iff.mp h).2, fun _ => rfl⟩
  contradiction

/-- The exhaustive fallback is a decision procedure with a very large worst case. -/
def solve (Γ : Env) (e : Raw) : Bool :=
  match probe Γ e with
  | some b => b
  | none => tryTypes (candidates Γ e) Γ e

theorem solve_exact (Γ e) : solve Γ e = true ↔ (synth Γ e).Satisfiable := by
  unfold solve
  cases h : probe Γ e with
  | some b => exact probe_correct h
  | none => exact exhaustive_exact Γ e

/-- Search only decides existence. Keep the full scheme, including instances
    that would exceed the bound used by the existential test. -/
def inferRaw (Γ : Env) (e : Raw) : Option Scheme :=
  if solve Γ e then some (synth Γ e) else none

end Reference
end Fresh
