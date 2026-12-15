import Yulang.DictionaryParameters

/-! Close the caller's root requirements under the selected where
clauses. The work list is computed from the declarations. A shared
subgoal is expanded just once, even when a declaration repeats it. -/
namespace Yulang.UnifiedInference.DictionaryParameters

open Roles (Goal Impl Subst candidates argsSize matchingSubst)

def premises (i : Impl) (g : Goal) : Subst := matchingSubst i.head g.args

variable {n : Nat} {Key Atom α : Type}
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

def children (g : Goal) : List Goal :=
  match candidates (scope δ σ).cores g with
  | [i] => i.constraints.map (fun c => c.subst (premises i g))
  | _ => []

theorem smaller (g : Goal) (c : Goal) (mem : c ∈ children δ σ g) :
    argsSize c.args < argsSize g.args := by
  unfold children at mem
  split at mem
  · rename_i i unique
    have hit := Roles.mem_candidates.mp (unique ▸ List.mem_singleton_self i :
      i ∈ candidates (scope δ σ).cores g)
    obtain ⟨q, h, rfl⟩ := List.mem_map.mp mem
    have lt := Roles.size_decreases (decreasing δ σ _ hit.1) h (matchingSubst i.head g.args)
    rw [Roles.matched_head hit.2] at lt
    exact lt
  · cases mem

inductive Reachable (roots : List Goal) : Goal → Prop where
  | root (q : Goal) : q ∈ roots → Reachable roots (q.subst σ.nominal)
  | child {g c : Goal} : Reachable roots g → c ∈ children δ σ g → Reachable roots c

def Closed (gs : List Goal) := ∀ g ∈ gs, ∀ c ∈ children δ σ g, c ∈ gs

private structure Complete (roots seen : List Goal) : Prop where
  reachable : ∀ g ∈ seen, Reachable δ σ roots g
  closed : Closed δ σ seen
  unique : seen.Nodup

private def visit : Nat → List Goal → Goal → List Goal
  | 0, seen, _ => seen
  | d+1, seen, g =>
    if g ∈ seen then seen else
      g :: (children δ σ g).foldl (visit d) seen

private theorem fold_ok (roots : List Goal) (f : List Goal → Goal → List Goal)
    (xs : List Goal) (seen : List Goal) (ok : Complete δ σ roots seen)
    (each : ∀ g ∈ xs, ∀ acc, Complete δ σ roots acc →
      Complete δ σ roots (f acc g) ∧ g ∈ f acc g ∧ acc ⊆ f acc g ∧
        ∀ c ∈ f acc g, c ∈ acc ∨ argsSize c.args ≤ argsSize g.args) :
    Complete δ σ roots (xs.foldl f seen) ∧ xs ⊆ xs.foldl f seen ∧ seen ⊆ xs.foldl f seen ∧
      ∀ c ∈ xs.foldl f seen, c ∈ seen ∨ ∃ g ∈ xs, argsSize c.args ≤ argsSize g.args := by
  induction xs generalizing seen with
  | nil => exact ⟨ok, List.nil_subset _, List.Subset.refl _, fun _ h => .inl h⟩
  | cons g xs ih =>
    obtain ⟨first, hit, keep, size⟩ := each g (.head _) seen ok
    obtain ⟨done, all, more, bound⟩ := ih _ first (fun c h => each c (.tail _ h))
    refine ⟨done, List.cons_subset.mpr ⟨more hit, all⟩, keep.trans more, ?_⟩
    intro c mem
    rcases bound c mem with old | ⟨q, h, le⟩
    · exact (size c old).imp_right fun le => ⟨g, .head _, le⟩
    · exact .inr ⟨q, .tail _ h, le⟩

private theorem visit_ok (roots : List Goal) (d : Nat) (g : Goal)
    (le : argsSize g.args < d) (reach : Reachable δ σ roots g)
    (seen : List Goal) (ok : Complete δ σ roots seen) :
    let new := visit δ σ d seen g
    Complete δ σ roots new ∧ g ∈ new ∧ seen ⊆ new ∧
      ∀ c ∈ new, c ∈ seen ∨ argsSize c.args ≤ argsSize g.args := by
  induction d generalizing g seen with
  | zero => omega
  | succ d ih =>
    simp only [visit]
    split
    · exact ⟨ok, by assumption, List.Subset.refl _, fun _ m => .inl m⟩
    · rename_i fresh
      have each := fun q h => ih q (Nat.lt_of_lt_of_le (smaller δ σ g q h)
        (Nat.le_of_lt_succ le)) (.child reach h)
      obtain ⟨done, all, keep, bound⟩ := fold_ok δ σ roots _ (children δ σ g) seen ok each
      refine ⟨⟨?_, ?_, List.nodup_cons.mpr ⟨?_, done.unique⟩⟩, .head _,
        fun _ m => .tail _ (keep m), ?_⟩
      · intro c m
        rcases List.mem_cons.mp m with rfl | h
        · exact reach
        · exact done.reachable c h
      · intro c m q h
        rcases List.mem_cons.mp m with rfl | hc
        · exact .tail _ (all h)
        · exact .tail _ (done.closed c hc q h)
      · intro h
        obtain ⟨q, m, sz⟩ := (bound g h).resolve_left fresh
        exact Nat.not_le_of_gt (smaller δ σ g q m) sz
      · intro c h
        rcases List.mem_cons.mp h with rfl | m
        · exact .inr (Nat.le_refl _)
        · exact (bound c m).imp_right fun ⟨q, hq, sz⟩ =>
            Nat.le_trans sz (Nat.le_of_lt (smaller δ σ g q hq))

private def start (seen : List Goal) (g : Goal) :=
  visit δ σ (argsSize g.args + 1) seen g

def closure (roots : List Goal) :=
  (roots.map (Goal.subst σ.nominal)).foldl (start δ σ) []

private theorem complete (roots : List Goal) :
    Complete δ σ roots (closure δ σ roots) ∧
      roots.map (Goal.subst σ.nominal) ⊆ closure δ σ roots := by
  have empty : Complete δ σ roots [] := ⟨by simp, by simp [Closed], by simp⟩
  have result := fold_ok δ σ roots (start δ σ) (roots.map (Goal.subst σ.nominal)) [] empty (by
    intro g m
    obtain ⟨q, h, rfl⟩ := List.mem_map.mp m
    exact visit_ok δ σ roots _ _ (Nat.lt_succ_self _) (.root q h))
  exact ⟨result.1, result.2.1⟩

theorem closure_unique (roots : List Goal) : (closure δ σ roots).Nodup :=
  (complete δ σ roots).1.unique

theorem closure_closed (roots : List Goal) : Closed δ σ (closure δ σ roots) :=
  (complete δ σ roots).1.closed

theorem closure_exact (roots : List Goal) (g : Goal) :
    g ∈ closure δ σ roots ↔ Reachable δ σ roots g := by
  obtain ⟨done, included⟩ := complete δ σ roots
  refine ⟨done.reachable g, ?_⟩
  intro h
  induction h with
  | root q m => exact included (List.mem_map_of_mem m)
  | child _ h ih => exact done.closed _ ih _ h

end Yulang.UnifiedInference.DictionaryParameters
