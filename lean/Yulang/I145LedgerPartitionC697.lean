import Yulang.I145ExactCallGoalC697

/-! The local inequality collector is correct for a single lexical binder
under *all* value/row valuations. Bounds mentioning the binder elsewhere
are not silently pruned. This proof is about the actual executable fold
used by makeLambda, not a hand-supplied solved packet. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (typeSlots rowSlots type_eval_agrees row_eval_agrees)

def changed (γ : Name n → Computation) (k : Name n) (x : Computation) : Name n → Computation :=
  fun j => if j = k then x else γ j

@[simp] theorem changed_at (γ : Name n → Computation) (k : Name n) (x : Computation) :
    changed γ k x k = x := by simp [changed]

theorem changed_else (γ : Name n → Computation) (k j : Name n) (x : Computation) (h : j ≠ k) :
    changed γ k x j = γ j := by simp [changed,h]

theorem unchangedTy (γ : Name n → Computation) (k : Name n) (x : Computation)
    (t : Ty n) (no : k ∉ typeSlots t) :
    t.eval Common.model (changed γ k x) = t.eval Common.model γ :=
  type_eval_agrees t _ _ (fun j mem => changed_else γ k j x (fun eq => no (eq ▸ mem)))

theorem unchangedRow (γ : Name n → Computation) (k : Name n) (x : Computation)
    (r : Row n) (no : k ∉ rowSlots r) :
    r.eval Common.model (changed γ k x) = r.eval Common.model γ :=
  row_eval_agrees r _ _ (fun j mem => changed_else γ k j x (fun eq => no (eq ▸ mem)))

theorem unchangedNeed (γ : Name n → Computation) (k : Name n) (x : Computation)
    (need : Need n) (no : k ∉ need.names) :
    need.Holds (changed γ k x) ↔ need.Holds γ := by
  cases need with
  | val a b =>
    change k ∉ typeSlots a ++ typeSlots b at no
    simp only [List.mem_append,not_or] at no
    simp only [Need.Holds,unchangedTy γ k x a no.1,unchangedTy γ k x b no.2]
  | eff a b =>
    change k ∉ rowSlots a ++ rowSlots b at no
    simp only [List.mem_append,not_or] at no
    simp only [Need.Holds,unchangedRow γ k x a no.1,unchangedRow γ k x b no.2]

def AllNeeds (γ : Name n → Computation) (goals : List (Need n)) : Prop :=
  ∀ need ∈ goals, need.Holds γ

def BoundMeaning (γ : Name n → Computation) (x : Computation) (p : Bounds n) : Prop :=
  (∀ t ∈ p.up, Common.Subtype x.1 (t.eval Common.model γ)) ∧
  (p.pureArg = true → Common.rowLe x.2 Common.rowEmpty) ∧ AllNeeds γ p.pass

theorem one_collect (k : Name n) (γ : Name n → Computation) (x : Computation)
    (p q : Bounds n) (constraint : Need n) (ran : collect k p constraint = some q) :
    BoundMeaning γ x q ↔ BoundMeaning γ x p ∧ constraint.Holds (changed γ k x) := by
  unfold collect at ran
  split at ran
  · rename_i trivial
    obtain rfl := Option.some.inj ran.symm
    exact ⟨fun i => ⟨i,cheap_guard_sound _ _ trivial⟩,And.left⟩
  · split at ran
    · rename_i absent
      obtain rfl := Option.some.inj ran.symm
      have missing : k ∉ constraint.names := by simpa using absent
      simp only [BoundMeaning,AllNeeds,List.forall_mem_append,List.forall_mem_singleton,
        unchangedNeed γ k x constraint missing]
      exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,
        fun ⟨h,z⟩ => ⟨h.1,h.2.1,h.2.2,z⟩⟩
    · split at ran
      · rename_i _ here bound _ _
        split at ran
        · rename_i accepted
          obtain rfl := Option.some.inj ran.symm
          obtain ⟨same,none⟩ := accepted
          subst here
          have missing : k ∉ typeSlots bound := by simpa using none
          simp only [Need.Holds,TyTerm.eval,changed_at,unchangedTy γ k x bound missing,
            BoundMeaning,List.forall_mem_append,List.forall_mem_singleton]
          exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun ⟨h,z⟩ => ⟨⟨h.1,z⟩,h.2⟩⟩
        · cases ran
      · rename_i _ here _ _
        split at ran
        · rename_i same
          obtain rfl := Option.some.inj ran.symm
          subst here
          simp only [Need.Holds,RowTerm.eval,changed_at,BoundMeaning,true_implies]
          exact ⟨fun h => ⟨⟨h.1,fun _ => h.2.1,h.2.2⟩,h.2.1⟩,
            fun ⟨h,z⟩ => ⟨h.1,z,h.2.2⟩⟩
        · cases ran
      · cases ran

theorem fold_collect (k : Name n) (γ : Name n → Computation) (x : Computation)
    (goals : List (Need n)) (p q : Bounds n)
    (ran : goals.foldlM (collect k) p = some q) :
    BoundMeaning γ x q ↔ BoundMeaning γ x p ∧ AllNeeds (changed γ k x) goals := by
  induction goals generalizing p with
  | nil =>
    obtain rfl := Option.some.inj ran.symm
    exact ⟨fun h => ⟨h,fun _ no => by cases no⟩,And.left⟩
  | cons a as ih =>
    cases result : collect k p a with
    | none => simp [List.foldlM_cons,result] at ran
    | some out =>
      simp only [List.foldlM_cons,result] at ran
      rw [ih out ran,one_collect k γ x p out a result]
      simp [AllNeeds,and_assoc]

theorem no_initial_constraints (γ : Name n → Computation) (x : Computation) :
    BoundMeaning γ x {} :=
  ⟨fun _ no => (by cases no),fun h => (by cases h),fun _ no => (by cases no)⟩

theorem collected_exact (k : Name n) (γ : Name n → Computation) (x : Computation)
    (goals : List (Need n)) (finished : Bounds n)
    (ran : goals.foldlM (collect k) {} = some finished) :
    BoundMeaning γ x finished ↔ AllNeeds (changed γ k x) goals := by
  rw [fold_collect k γ x goals {} finished ran]
  exact ⟨And.right,fun h => ⟨no_initial_constraints _ _,h⟩⟩

end Yulang.I145.C697.Emitter
