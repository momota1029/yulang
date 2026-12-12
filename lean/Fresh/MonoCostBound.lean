import Fresh.MonoCost

/-! Multiplicities count. Every chosen dot came from some arm of a
    declaration, so each occurrence of a name pays for at most two
    patch operations at the same address. -/
namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

namespace Cost

theorem sum_uniform {α : Type} (xs : List α) (w : α → Nat) (H : Nat)
    (all : ∀ i ∈ xs, w i ≤ H) : (xs.map w).sum ≤ xs.length * H := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    have first := all i (.head _)
    have tail := ih fun j h => all j (.tail _ h)
    omega

theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem arm_weight (i t) (w : Nat → Nat) (a : Action) :
    ((a.dots i t).map fun d => w d.site.caller).sum ≤ w i := by
  cases a <;> simp [Action.dots,dotAt]

theorem body_weight (i t) (w : Nat → Nat) (b : Body) :
    ((b.arms.flatMap (Action.dots i t)).map fun d => w d.site.caller).sum ≤ 2 * w i := by
  cases b with
  | one a =>
    have h := arm_weight i t w a
    simp only [Body.arms,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    omega
  | ifZero a b =>
    have h := arm_weight i t w a
    have l := arm_weight i t w b
    simp only [Body.arms,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.sum_append]
    omega

theorem names_weight (ds : Definitions) (names : List Nat) (w : Nat → Nat) :
    ((names.flatMap fun i => (ds.body i).arms.flatMap
      (Action.dots i (ds.param i).ty)).map fun d => w d.site.caller).sum ≤
      2 * (names.map w).sum := by
  induction names with
  | nil => simp
  | cons i is ih =>
    have h := body_weight i (ds.param i).ty w (ds.body i)
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

end Cost

theorem work_uniform (ds : Definitions) (plan : Scc.Plan) (H : Nat)
    (names : ∀ i ∈ ds.names, Index.height i ≤ H)
    (calls : ∀ s ∈ plan, Index.height s.1.site.caller ≤ H) :
    (assembleMetered ds plan).2 ≤ (3 * ds.names.length + 2 * plan.length) * H := by
  have a := Cost.sum_uniform ds.names Index.height H names
  have b := Cost.sum_uniform plan (fun s => Index.height s.1.site.caller) H calls
  have c := work_le ds plan
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

variable {ds : Definitions} {plan : Scc.Plan}

theorem plan_weight_le (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    (w : Nat → Nat) :
    (plan.map fun s => w s.1.site.caller).sum ≤ 2 * (ds.names.map w).sum := by
  have eq := Cost.perm_sum (res.sites.map (fun d => w d.site.caller))
  rw [List.map_map] at eq
  exact Nat.le_trans (Nat.le_of_eq eq) (Cost.names_weight ds ds.names w)

theorem plan_length_le (res : Scc.Online.Resolves ds.group [] ds.group.dots plan) :
    plan.length ≤ 2 * ds.names.length := by
  have one {α : Type} (xs : List α) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
  have h := plan_weight_le res (fun _ => 1)
  rw [one,one] at h
  exact h

theorem work_resolved (res : Scc.Online.Resolves ds.group [] ds.group.dots plan) :
    (assembleMetered ds plan).2 ≤ 7 * (ds.names.map Index.height).sum := by
  have h := plan_weight_le res Index.height
  have b := work_le ds plan
  omega

theorem work_resolved_uniform (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    (H : Nat) (names : ∀ i ∈ ds.names, Index.height i ≤ H) :
    (assembleMetered ds plan).2 ≤ 7 * ds.names.length * H := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans (work_resolved res)
    (Nat.mul_le_mul_left _ (Cost.sum_uniform ds.names Index.height H names))

end Fresh.Mono
