import Fresh.CaptureLet

/-!
Additional subtype constraints use the same numbering as the generated
output. The inequality may have variables on both sides. Its meaning is
the existing observational preorder on the two evaluated type expressions.
-/
namespace Fresh.Capture

structure Inequality where
  lower : Symbolic
  upper : Symbolic
  deriving Repr

def Inequality.ids (b : Inequality) := refs b.lower ++ refs b.upper

def Inequality.Holds (σ : Assignment) (b : Inequality) :=
  Below (b.lower.eval σ) (b.upper.eval σ)

structure Bounded where
  scheme : Package
  shared : List Inequality
  perUse : List Inequality

/-- Reject references to gaps in a sparse environment or past the last
    binder. Such slots must never receive the default from assign. -/
def attach (Δ : List Symbolic) (e : Raw) (bs : List Inequality) : Option Bounded :=
  let (outer, s) := collect Δ e
  if bs.all (fun b => b.ids.all fun i =>
      decide (i ∈ outer) || (s.start ≤ i && i < s.start + s.arity)) then
    let (shared, perUse) := bs.partition fun b => outerOnly s.start b.ids
    some ⟨s, shared, perUse⟩
  else none

def Scoped (Δ : List Symbolic) (e : Raw) (bs : List Inequality) :=
  ∀ b ∈ bs, ∀ i ∈ b.ids,
    i ∈ captured Δ ∨ (first Δ ≤ i ∧ i < first Δ + e.slots)

def Bounded.Models (s : Bounded) (ρ : Assignment) (rhs : List Input)
    (uses : List (List Input)) (ts : List Ty) :=
  s.scheme.run ρ rhs uses = some ts ∧
  (∀ b ∈ s.shared, Inequality.Holds ρ b) ∧
  ∀ xs ∈ rhs :: uses, ∀ b ∈ s.perUse, Inequality.Holds (extend s.scheme.start ρ xs) b

theorem attach_exact (Δ e bs s) :
    attach Δ e bs = some s ↔ Scoped Δ e bs ∧
      s = ⟨prepare Δ e, (bs.partition fun b => outerOnly (first Δ) b.ids).1,
        (bs.partition fun b => outerOnly (first Δ) b.ids).2⟩ := by
  simp [attach, prepare, collect, first, Scoped, List.all_eq_true, Bool.or_eq_true,
    Bool.and_eq_true]
  exact fun _ => eq_comm

private theorem bound_fixed (b : Inequality) (ρ τ : Assignment)
    (h : ∀ i ∈ b.ids, ρ i = τ i) : Inequality.Holds ρ b ↔ Inequality.Holds τ b := by
  obtain ⟨lo,hi⟩ := List.forall_mem_append.mp h
  simp only [Inequality.Holds, eval_fixed lo, eval_fixed hi]

/-- Equality of the solution sets for the original, unsplit inequalities
    and the package. The outer valuation is outside the quantifier on uses. -/
theorem bounded_exact (Δ e bs ρ rhs uses ts) :
    (∃ s, attach Δ e bs = some s ∧ s.Models ρ rhs uses ts) ↔
      Scoped Δ e bs ∧
      (rhs :: uses).mapM (synth (concrete ρ Δ) e).instantiate = some ts ∧
      ∀ xs ∈ rhs :: uses, ∀ b ∈ bs, Inequality.Holds (extend (first Δ) ρ xs) b := by
  simp only [attach_exact, and_assoc, exists_and_left, exists_eq_left, Bounded.Models, run_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨shared,perUse⟩ xs hx
    exact (split_exact _ _ bound_fixed _ _ _ _).mpr ⟨shared, perUse xs hx⟩
  · intro h
    have both xs hx := (split_exact _ _ bound_fixed _ _ _ _).mp (h xs hx)
    exact ⟨(both rhs List.mem_cons_self).1, fun xs hx => (both xs hx).2⟩

/-- An actual generated application to a known arrow tests precisely the
    inequality between the argument and the domain, in either scope. -/
theorem argument_bound (σ : Assignment) (i : Nat) (out arg : Symbolic) :
    Constraint.check σ (.callable (.arr i out) arg) = true ↔
      Inequality.Holds σ ⟨arg, .param i⟩ := by
  simp [Constraint.check, Symbolic.eval, accepts, any_ok, Inequality.Holds, input_exact]

/-- Capture x : α and f : α → α. The new parameter in λg. f (g x)
    is assigned β → γ independently at each use. -/
def callback := prepare [.param 0, .arr 0 (.param 0)]
  (.lam (.app (.var 2) (.app (.var 0) (.var 1))))

theorem callback_exact (ρ : Assignment) (β γ : Input) :
    (callback.runLocal ρ [.arr β γ]).isSome = true ↔
      Below (ρ 0).ty β.ty ∧ Below γ.ty (ρ 0).ty := by
  rw [← input_exact, ← input_exact]
  simp only [Package.runLocal, show callback.arity = 1 from rfl, List.length_cons, List.length_nil,
    ↓reduceIte, Output.run, Option.isSome_ite]
  simp
  rw [show callback.perUse.constraints = [.callable (.param 1) (.param 0),
    .callable (.arr 0 (.param 0)) (.result (.param 1) (.param 0))] from rfl]
  simp only [List.forall_mem_cons, Constraint.check, Symbolic.eval,
    show callback.start = 1 from rfl, show extend 1 ρ [.arr β γ] 1 = .arr β γ from rfl,
    show extend 1 ρ [.arr β γ] 0 = ρ 0 from rfl, Input.ty, accepts, any_ok, Bool.and_true]
  cases h : accepts (ρ 0).ty β.test <;> simp [invoke, h]

private theorem success (ρ : Assignment) (rhs uses) :
    (callback.run ρ rhs uses).isSome = true ↔
      ∀ xs ∈ rhs :: uses, (callback.runLocal ρ xs).isSome = true := by
  have go (ws : List (List Input)) : (ws.mapM (callback.runLocal ρ)).isSome = true ↔
      ∀ xs ∈ ws, (callback.runLocal ρ xs).isSome = true := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      rw [List.forall_mem_cons, ← ih, List.mapM_cons]
      cases callback.runLocal ρ x <;> cases xs.mapM (callback.runLocal ρ) <;> simp
  exact go (rhs :: uses)

/-- Freshening the captured α would admit both requests. With one shared
    α there is no RHS witness that can make them succeed together. -/
theorem cannot_freshen_capture :
    (∀ a : Input, ∃ ρ, (callback.run ρ [.arr a a] [[.arr a a]]).isSome = true) ∧
    ¬ ∃ ρ rhs, (callback.run ρ rhs
      [[.arr (.atom .int) (.atom .int)], [.arr (.atom .str) (.atom .str)]]).isSome = true := by
  constructor
  · intro a
    exact ⟨fun _ => a, by simp [success, callback_exact, Below.refl]⟩
  · rintro ⟨ρ,rhs,ok⟩
    have all := (success _ _ _).mp ok
    have hi := (callback_exact ρ (.atom .int) (.atom .int)).mp (all _ (by simp))
    have hs := (callback_exact ρ (.atom .str) (.atom .str)).mp (all _ (by simp))
    have bad := hi.2 (.atom .str) (hs.1 _ (by simp [Input.ty, accepts]))
    simp [Input.ty, accepts] at bad

end Fresh.Capture
