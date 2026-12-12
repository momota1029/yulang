import Fresh.Capture

namespace Fresh.Capture

/-- A use may request a supertype of its inferred type. Keep the positions
    aligned even when the same function appears at several different types. -/
inductive Fits : List Ty → List Ty → Prop where
  | nil : Fits [] []
  | cons : Below x t → Fits xs ts → Fits (x :: xs) (t :: ts)

def Package.Admits (s : Package) (ρ : Assignment) (ts : List Ty) :=
  ∃ rhs uses u us, s.run ρ rhs uses = some (u :: us) ∧ Fits us ts

private theorem decorate_shift (e : Raw) (σ τ : Assignment) (n m : Nat)
    (h : ∀ j, σ (n+j) = τ (m+j)) :
    decorate σ n e = decorate τ m e := by
  induction e generalizing n m with
  | var | lit => rfl
  | lam b ih =>
    simp only [decorate, show σ n = τ m from h 0, Expr.lam.injEq, true_and]
    exact ih _ _ (fun j => by simpa only [Nat.add_assoc] using h (1+j))
  | record k a ih | get a k ih => simp only [decorate, ih _ _ h]
  | app f a fi ai =>
    simp only [decorate, fi _ _ h, Expr.app.injEq, true_and]
    exact ai _ _ (fun j => by simpa only [Nat.add_assoc] using h (f.slots+j))
  | branch c a b ci ai bi =>
    simp only [decorate, ci _ _ h, Expr.branch.injEq, true_and]
    exact ⟨ai _ _ (fun j => by simpa only [Nat.add_assoc] using h (c.slots+j)),
      bi _ _ (fun j => by simpa only [Nat.add_assoc] using h (c.slots+(a.slots+j)))⟩

private theorem checks (Δ e ρ xs) :
    let n := first Δ
    let s := prepare Δ e
    (generate Δ n e).constraints.all (Constraint.check (extend n ρ xs)) =
      (s.shared.all (Constraint.check ρ) &&
        s.perUse.constraints.all (Constraint.check (extend n ρ xs))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact split_exact deps (fun σ c => Constraint.check σ c = true)
    (fun _ _ _ h => by rw [check_fixed h]) _ _ _ _

/-- The reference generator has a ground environment and numbers binders
    from zero. The package has already been built with a symbolic environment. -/
theorem one_eq (Δ e ρ xs) :
    let s := prepare Δ e
    (if s.shared.all (Constraint.check ρ) then s.runLocal ρ xs else none) =
      (synth (concrete ρ Δ) e).instantiate xs := by
  intro s
  by_cases len : xs.length = e.slots
  · rw [instantiate_eq _ _ _ len]
    have shift := decorate_shift e (extend (first Δ) ρ xs) (assign xs) (first Δ) 0
      (fun j => by simp [local_slot])
    rw [← shift, ← concrete_fixed Δ ρ xs]
    unfold concrete
    rw [← generate_eq]
    simp only [Package.runLocal, show s.arity = e.slots from rfl, len, ↓reduceIte,
      show s.start = first Δ from rfl, Output.run, checks]
    change (if s.shared.all _ then
        (if s.perUse.constraints.all _ then some (s.perUse.body.eval _) else none) else none) =
      (if s.shared.all _ && s.perUse.constraints.all _ then some (s.perUse.body.eval _) else none)
    cases s.shared.all (Constraint.check ρ) <;> rfl
  · simp [s, prepare, collect, Package.runLocal, Scheme.instantiate, synth, len]

/-- Equality of results, including failure and arity errors, for every
    outer assignment, RHS witness and finite list of local witnesses. -/
theorem run_eq (Δ e ρ rhs uses) :
    (prepare Δ e).run ρ rhs uses =
      (rhs :: uses).mapM (synth (concrete ρ Δ) e).instantiate := by
  have eq : (synth (concrete ρ Δ) e).instantiate = fun xs =>
      if (prepare Δ e).shared.all (Constraint.check ρ) then
        (prepare Δ e).runLocal ρ xs else none :=
    funext fun xs => (one_eq Δ e ρ xs).symm
  rw [eq, Package.run]
  cases (prepare Δ e).shared.all (Constraint.check ρ) <;> simp [List.mapM_cons]

private theorem uses_iff (s : Scheme) (ts : List Ty) :
    (∃ uses us, List.mapM s.instantiate uses = some us ∧ Fits us ts) ↔
      ∀ t ∈ ts, s.Instance t := by
  constructor
  · rintro ⟨uses,us,ok,fits⟩
    induction fits generalizing uses with
    | nil => simp
    | @cons x t xs ts le _ ih =>
      cases uses with
      | nil => simp at ok
      | cons w ws =>
        simp [List.mapM_cons, Option.bind_eq_some_iff] at ok
        obtain ⟨hx, ht⟩ := ok
        exact List.forall_mem_cons.mpr ⟨⟨w, _, hx, le⟩, ih ws ht⟩
  · intro h
    induction ts with
    | nil => exact ⟨[], [], rfl, .nil⟩
    | cons t ts ih =>
      obtain ⟨⟨w,x,ok,le⟩,tail⟩ := List.forall_mem_cons.mp h
      obtain ⟨ws,xs,rest,fits⟩ := ih tail
      exact ⟨w :: ws, x :: xs, by simp [List.mapM_cons, ok, rest], .cons le fits⟩

/-- The generalization path of a pure let. The defining expression must
    itself be typable, even if the list of requested use types is empty. -/
theorem let_exact (Δ e ρ ts) :
    (prepare Δ e).Admits ρ ts ↔
      (∃ u, Derives (fun _ => True) (concrete ρ Δ) e u) ∧
      ∀ t ∈ ts, Derives (fun _ => True) (concrete ρ Δ) e t := by
  simp only [Package.Admits, run_eq, synth_principal]
  constructor
  · rintro ⟨rhs,uses,u,us,h,fits⟩
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    obtain ⟨hr, hu⟩ := h
    exact ⟨⟨_, rhs, _, hr, .refl _⟩, (uses_iff _ ts).mp ⟨uses, _, hu, fits⟩⟩
  · rintro ⟨⟨_, rhs, u, hr, _⟩, h⟩
    obtain ⟨uses, us, hu, fits⟩ := (uses_iff _ ts).mpr h
    exact ⟨rhs, uses, u, us, by simp [List.mapM_cons, hr, hu], fits⟩

/-- For λy. x, every instance can vary its argument while the result
    remains the same captured slot, including when i is not zero. -/
theorem constant (i : Nat) (ρ : Assignment) (rhs : Input) (uses : List Input) :
    (prepare [.param i] (.lam (.var 1))).run ρ [rhs] (uses.map fun a => [a]) =
      some ((rhs :: uses).map fun a => Ty.arr a (ρ i).ty) := by
  rw [run_eq]
  have go (as : List Input) :
      (as.map fun a => [a]).mapM (synth (concrete ρ [.param i]) (.lam (.var 1))).instantiate =
        some (as.map fun a => Ty.arr a (ρ i).ty) := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  exact go (rhs :: uses)

end Fresh.Capture
