import Yulang.DemandDagEarlier

/-!
# The finite universe of projected value demands

Only pair, variant, union and intersection targets can expose smaller
targets during projection. Keep the input order and repeated subterms
so a list of all candidates can be built in one traversal.
-/

namespace Yulang.Demand.Interface.Dag

open SignedStructural
open StructuralDecisions (nodes)

variable {d : Nat} {K ι : Type}
local notation "T" => Ty d K
local notation "O" => Output (ι ⊕ Nat) d K
local notation "A" => Test (ι ⊕ Nat) d K

private def targetsAcc : T → List T → List T
  | t@(.pair a b), tail | t@(.inter a b), tail | t@(.union a b), tail =>
    t :: targetsAcc a (targetsAcc b tail)
  | t@(.variant _ a), tail => t :: targetsAcc a tail
  | t, tail => t :: tail

def targets (t : T) : List T := targetsAcc t []

private theorem targets_acc (t : T) (tail : List T) :
    targetsAcc t tail = targets t ++ tail := by
  unfold targets
  induction t generalizing tail with
  | pair a b l r | inter a b l r | union a b l r =>
    rw [targetsAcc, targetsAcc, l, l (targetsAcc b []), r tail]
    simp [List.append_assoc]
  | variant _ a ih => rw [targetsAcc, targetsAcc, ih]; rfl
  | _ => rfl

theorem targets_eq (t : T) : targets t = t :: (match t with
    | .pair a b | .inter a b | .union a b => targets a ++ targets b
    | .variant _ a => targets a
    | _ => []) := by
  cases t with
  | pair a b | inter a b | union a b =>
    exact congrArg (List.cons _) (targets_acc a (targets b))
  | _ => rfl

theorem targets_self (t : T) : t ∈ targets t := by
  rw [targets_eq]
  exact List.mem_cons_self

theorem targets_size (t : T) : (targets t).length ≤ StructuralDecisions.nodes t := by
  induction t <;> rw [targets_eq, nodes] <;> simp only [List.length_cons,
    List.length_append, List.length_nil] <;> omega

theorem targets_trans {u t w : T} (hu : u ∈ targets t) (hw : w ∈ targets u) :
    w ∈ targets t := by
  induction t generalizing u with
  | pair a b l r | inter a b l r | union a b l r =>
    rw [targets_eq] at hu ⊢
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | ha | hb
    · rw [targets_eq] at hw
      simpa only [List.mem_cons, List.mem_append] using hw
    · exact .inr (.inl (l ha hw))
    · exact .inr (.inr (r hb hw))
  | variant _ a ih =>
    rw [targets_eq] at hu ⊢
    rcases List.mem_cons.mp hu with rfl | ha
    · rwa [targets_eq] at hw
    · exact List.mem_cons_of_mem _ (ih ha hw)
  | _ =>
    rw [targets_eq] at hu
    obtain rfl := List.mem_singleton.mp hu
    exact hw

private def Within (t : T) (q : Circuit A) :=
  Requires q (fun _ a => ∃ u, a = Need.value u ∧ u ∈ targets t)

private theorem Within.weaken {t u : T} {q : Circuit A}
    (h : Within u q) (hu : u ∈ targets t) : Within t q := by
  intro j a mem
  obtain ⟨w, eq, hw⟩ := h j a mem
  exact ⟨w, eq, targets_trans hu hw⟩

private theorem within_yes {t : T} : Within (ι := ι) t .yes := by
  intro j a h
  simp at h

private theorem within_no {t : T} : Within (ι := ι) t .no := by
  intro j a h
  simp at h

private theorem Within.conj {t : T} {p q : Circuit A} (l : Within t p) (r : Within t q) :
    Within t (p.conj q) := by
  unfold Circuit.conj
  split
  · exact within_no
  · exact within_no
  · exact r
  · exact l
  · exact Budget.requires_both.mpr ⟨l, r⟩

private theorem Within.disj {t : T} {p q : Circuit A} (l : Within t p) (r : Within t q) :
    Within t (p.disj q) := by
  unfold Circuit.disj
  split
  · exact within_yes
  · exact within_yes
  · exact r
  · exact l
  · intro j x mem
    rw [Circuit.atoms_either, List.mem_append] at mem
    exact mem.elim (l j x) (r j x)

private theorem Within.union {a b : T} {p q : Circuit A} (l : Within a p) (r : Within b q) :
    Within (.union a b) (p.disj q) := by
  apply (l.weaken _).disj (r.weaken _) <;>
    rw [targets_eq] <;> simp [targets_self]

private theorem Within.inter {a b : T} {p q : Circuit A} (l : Within a p) (r : Within b q) :
    Within (.inter a b) (p.conj q) := by
  apply (l.weaken _).conj (r.weaken _) <;>
    rw [targets_eq] <;> simp [targets_self]

variable [DecidableEq K]

theorem targets_test (o : O) (t : T) :
    Requires (o.test t) (fun _ a => ∃ u, a = Need.value u ∧ u ∈ targets t) := by
  change Within t (o.test t)
  induction o generalizing t with
  | known s =>
    have check (u : T) : Within (ι := ι) u
        (if StructuralDecisions.checkSigned s u then .yes else .no) := by
      split
      · exact within_yes
      · exact within_no
    cases t with
    | top => exact within_yes
    | _ => exact check _
  | slot i =>
    have atom (u : T) : Within u (.atom (.value i u)) := by
      cases i with
      | inl i =>
        intro j x mem
        cases x <;> simp [Need.atReg] at mem
      | inr i =>
        exact (Budget.requires_reg (i := i) (x := .value u)).mpr ⟨u, rfl, targets_self u⟩
    cases t with
    | top => exact within_yes
    | _ => exact atom _
  | join p q l r =>
    have prod (u : T) := (l u).conj (r u)
    cases t with
    | top => exact within_yes
    | _ => exact prod _
  | pair p q l r =>
    induction t with
    | top => exact within_yes
    | union _ _ x y => exact x.union y
    | inter _ _ x y => exact x.inter y
    | pair a b =>
      exact ((l a).weaken (t := .pair a b) (by rw [targets_eq]; simp [targets_self])).conj
        ((r b).weaken (by rw [targets_eq]; simp [targets_self]))
    | _ => exact within_no
  | tag l p ih =>
    induction t with
    | top => exact within_yes
    | union _ _ x y => exact x.union y
    | inter _ _ x y => exact x.inter y
    | variant j a =>
      change Within (.variant j a) (if l = j then p.test a else .no)
      split
      · exact (ih a).weaken (by rw [targets_eq]; simp [targets_self])
      · exact within_no
    | _ => exact within_no

variable {m : Nat}

def targetBudget (m : Nat) (t : T) : List (Nat × Need d K) :=
  (targets t).flatMap fun u => (List.range m).map fun j => (j, Need.value u)

omit [DecidableEq K] in
theorem targetBudget_size (m : Nat) (t : T) : (targetBudget m t).length ≤ m * nodes t := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left m (targets_size t))
  unfold targetBudget
  induction targets t with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add_right ih _

omit [DecidableEq K] in
theorem targetBudget_mem {j : Nat} {a : Need d K} {t : T} :
    (j, a) ∈ targetBudget m t ↔ j < m ∧ ∃ u, a = Need.value u ∧ u ∈ targets t := by
  simp only [targetBudget, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, k, hk, rfl, rfl⟩
    exact ⟨hk, u, rfl, hu⟩
  · rintro ⟨hj, u, rfl, hu⟩
    exact ⟨u, hu, j, hj, rfl, rfl⟩

theorem targetBudget_requires {p : O} {u t : T}
    (h : EarlierOut m p) (hu : u ∈ targets t) :
    Requires (p.test u) (fun j a => (j, a) ∈ targetBudget m t) := by
  intro j a mem
  obtain ⟨w, eq, hw⟩ := targets_test p u j a mem
  exact targetBudget_mem.mpr ⟨h.requires u j a mem, w, eq, targets_trans hu hw⟩

/-- One finite list covers all reachable register demands, including
both branches of nested alternatives, without expanding register uses. -/
theorem value_budget {lookup : Nat → Option (Port (ι ⊕ Nat) d K)} {o : O}
    (scope : ∀ i p, lookup i = some p → Earlier i p) (early : EarlierOut m o) (t : T) :
    ∃ B : List (Nat × Need d K), B.length ≤ m * StructuralDecisions.nodes t ∧
      Requires (o.test t) (fun i x => (i, x) ∈ B) ∧
      ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p →
        Requires (Need.project x p) (fun j y => (j, y) ∈ B) := by
  refine ⟨targetBudget m t, targetBudget_size m t,
    targetBudget_requires early (targets_self t), ?_⟩
  intro i x mem p hp
  obtain ⟨lt, u, rfl, hu⟩ := targetBudget_mem.mp mem
  exact targetBudget_requires ((scope i p hp).1.weaken (Nat.le_of_lt lt)) hu

end Yulang.Demand.Interface.Dag
