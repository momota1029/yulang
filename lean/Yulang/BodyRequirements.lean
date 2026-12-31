import Std

/-!
# Residual checks for pure bodies with fixed signatures

A lexical observation demands an exact descriptor. A resolved operation
takes ordered children with declared descriptors and has a fixed result.
Descriptors may include a representation. Constants are nullary calls.
The rules model success and the result descriptor. Resolution, depth,
effects and recovery of diagnostics remain obligations of the caller.
-/
namespace Yulang.UnifiedInference.BodyRequirements

variable {N T : Type}

inductive Body (N T : Type) where
  | input (name : N) (tag : T)
  | call (result : T) (args : List (T × Body N T))

structure Summary (N T : Type) where
  result : T
  aligned : Bool
  needs : List (N × T)

private theorem child {t : T} {args : List (T × Body N T)} {a : T × Body N T}
    (h : a ∈ args) : sizeOf a.2 < sizeOf (Body.call t args) := by
  cases a
  have le := List.sizeOf_lt_of_mem h
  simp at le ⊢
  omega

variable [DecidableEq T]

def Body.check (env : N → Option T) : Body N T → Option T
  | .input x t => if env x = some t then some t else none
  | .call t args =>
    if (args.map (fun a => (a.1, a.2.check env))).all (fun a => decide (a.2 = some a.1))
    then some t else none
termination_by b => sizeOf b
decreasing_by exact child (by assumption)

def Summary.call (t : T) (args : List (T × Summary N T)) : Summary N T :=
  ⟨t, args.all (fun a => a.2.aligned && decide (a.2.result = a.1)),
    args.flatMap (fun a => a.2.needs)⟩

def Body.project : Body N T → Summary N T
  | .input x t => ⟨t, true, [(x, t)]⟩
  | .call t args => Summary.call t (args.map fun a => (a.1, a.2.project))
termination_by b => sizeOf b
decreasing_by exact child (by assumption)

def test (env : N → Option T) (xs : List (N × T)) : Bool :=
  xs.all fun a => decide (env a.1 = some a.2)

def Summary.read (env : N → Option T) (p : Summary N T) : Option T :=
  if p.aligned && test env p.needs then some p.result else none

theorem Summary.accepts (env : N → Option T) (p : Summary N T) (t : T) :
    p.read env = some t ↔ p.aligned = true ∧ p.result = t ∧ test env p.needs = true := by
  simp [read, and_left_comm, and_comm]

/-- A parent may use the summary of any independently checked child. -/
theorem Summary.compose (env : N → Option T) (t : T) (args : List (T × Summary N T)) :
    (call t args).read env =
      if args.all (fun a => decide (a.2.read env = some a.1)) then some t else none := by
  unfold read
  simp only [call, test, List.all_flatMap]
  congr 1
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  simp [and_assoc, and_comm, forall_and]

theorem Body.project_exact (env : N → Option T) (b : Body N T) :
    b.project.read env = b.check env := by
  cases b with
  | input => simp [project, check, Summary.read, test]
  | call t args =>
    rw [project, Summary.compose, check]
    have eq : args.map (fun a => (a.1, a.2.check env)) =
        args.map (fun a => (a.1, a.2.project.read env)) := by
      apply List.map_congr_left
      intro a ha
      rw [project_exact env a.2]
    simp only [eq, List.all_map, Function.comp_def]
termination_by sizeOf b
decreasing_by exact child (by assumption)

theorem conflict (env : N → Option T) (p : Summary N T) {x : N} {a b : T}
    (ha : (x, a) ∈ p.needs) (hb : (x, b) ∈ p.needs) (ne : a ≠ b) :
    p.read env = none := by
  have fail : test env p.needs ≠ true := by
    intro h
    simp only [test, List.all_eq_true, decide_eq_true_iff] at h
    exact ne (Option.some.inj ((h _ ha).symm.trans (h _ hb)))
  simp [Summary.read, fail]

variable [DecidableEq N]

theorem dedup (env : N → Option T) (xs : List (N × T)) :
    test env xs.eraseDups = test env xs := by
  rw [Bool.eq_iff_iff]
  simp [test, List.all_eq_true]

/-- After the first success the static child checks and result descriptor
are fixed. Only the distinct lexical checks are needed in a new scope. -/
theorem Body.recheck {old : N → Option T} {b : Body N T} {t : T}
    (ok : b.check old = some t) (env : N → Option T) :
    b.check env = if test env b.project.needs.eraseDups then some t else none := by
  rw [← project_exact, Summary.accepts] at ok
  rw [← project_exact, Summary.read, ok.1, Bool.true_and, ok.2.1, dedup]

/-- A set of names suffices to preserve an earlier success under every
partial reassignment iff it contains each name read by the body. The
reverse test can remove just one name, even with a singleton tag type. -/
theorem Body.support_iff {old : N → Option T} {b : Body N T} {t : T}
    (ok : b.check old = some t) (keep : N → Prop) :
    (∀ env : N → Option T, (∀ x, keep x → env x = old x) → b.check env = some t) ↔
      ∀ a ∈ b.project.needs, keep a.1 := by
  rw [← project_exact, Summary.accepts] at ok
  constructor
  · intro sufficient a ha
    apply Classical.byContradiction
    intro absent
    let env := fun x => if x = a.1 then none else old x
    have success := sufficient env (by
      intro x hx
      have ne : x ≠ a.1 := by
        intro eq
        exact absent (eq ▸ hx)
      simp [env, ne])
    rw [← project_exact, Summary.accepts] at success
    have h := success.2.2
    simp only [test, List.all_eq_true, decide_eq_true_iff] at h
    have bad := h a ha
    simp [env] at bad
  · intro covers env agree
    rw [← project_exact, Summary.accepts]
    refine ⟨ok.1, ok.2.1, ?_⟩
    have h := ok.2.2
    simp only [test, List.all_eq_true, decide_eq_true_iff] at h ⊢
    intro a ha
    exact (agree a.1 (covers a ha)).trans (h a ha)


private theorem distinct (xs : List (N × T)) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A bound on residual comparisons independent of body depth. -/
theorem Body.support_bound {old : N → Option T} {b : Body N T} {t : T}
    (ok : b.check old = some t) (names : List N)
    (covers : ∀ a ∈ b.project.needs, a.1 ∈ names) :
    b.project.needs.eraseDups.length ≤ names.length := by
  rw [← project_exact, Summary.accepts] at ok
  have h := ok.2.2
  simp only [test, List.all_eq_true, decide_eq_true_iff] at h
  refine Nat.le_trans ((distinct _).length_le_of_subset ?_)
    (List.length_filterMap_le (fun x => (old x).map (fun u => (x, u))) names)
  intro a ha
  have mem := List.mem_eraseDups.mp ha
  exact List.mem_filterMap.mpr ⟨a.1, covers _ mem, by simp [h _ mem]⟩

end Yulang.UnifiedInference.BodyRequirements
