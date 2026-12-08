import Yulang.I146EscapingCorrelationC699

/-! Local obligation conservation for the actual higher-order writer.
Length equality is interpreted only together with preservation in order. -/
namespace Yulang.I146.C699.Local.Higher

open Core.PresenceGeneration (TyTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Build Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local

def Prefix (a b : List α) : Prop := ∃ tail, b = a ++ tail

theorem prefix_refl (a : List α) : Prefix a a := ⟨[],(List.append_nil _).symm⟩

theorem prefix_trans {a b c : List α} (l : Prefix a b) (r : Prefix b c) : Prefix a c := by
  obtain ⟨x,e⟩ := l
  obtain ⟨y,f⟩ := r
  exact ⟨x++y,by rw [f,e,List.append_assoc]⟩

theorem prefix_length_eq {a b : List α} (p : Prefix a b) (n : b.length = a.length) : b = a := by
  obtain ⟨rest,rfl⟩ := p
  have h : rest.length = 0 := by rw [List.length_append] at n; omega
  obtain rfl := List.length_eq_zero_iff.mp h
  exact List.append_nil _

def Well (a : State n) : Prop :=
  (∀ i ∈ a.active, i < a.internal.next) ∧
    ∀ d ∈ a.localDemands, ∃ j ∈ a.active, d.owner = .formal j

structure Ext (a b : State n) : Prop where
  next : a.internal.next ≤ b.internal.next
  active : b.active = a.active
  calls : Prefix a.internal.calls b.internal.calls
  demands : Prefix a.localDemands b.localDemands
  well : Well b

theorem ext_refl (a : State n) (w : Well a) : Ext a a :=
  ⟨Nat.le_refl _,rfl,prefix_refl _,prefix_refl _,w⟩

theorem ext_trans {a b c : State n} (ab : Ext a b) (bc : Ext b c) : Ext a c :=
  ⟨Nat.le_trans ab.next bc.next,bc.active.trans ab.active,prefix_trans ab.calls bc.calls,
    prefix_trans ab.demands bc.demands,bc.well⟩

theorem ext_discharge {a b : State n} (ab : Ext a b) (key : Nat) : Ext a (b.discharge key) :=
  ⟨ab.next,ab.active,ab.calls,ab.demands,ab.well⟩

theorem prefix_under_equal_lengths {a b : State n} (r : Ext a b) (same : onlyLocalProgress a b = true) :
    b.internal.calls = a.internal.calls ∧ b.localDemands = a.localDemands ∧ b.active = a.active := by
  have h₁ := (Bool.and_eq_true_iff.mp same).1
  obtain ⟨l,r₁⟩ := Bool.and_eq_true_iff.mp h₁
  exact ⟨prefix_length_eq r.calls (eq_of_beq l),prefix_length_eq r.demands (eq_of_beq r₁),r.active⟩

theorem prior_head_saved {j : Nat} {a : List (Demand n)}
    (f : ∀ c ∈ a, c.owner ≠ .formal j) : withheld j a = a := by
  unfold withheld
  apply List.filter_eq_self.mpr
  intro c mem
  simp [matchOwner,f c mem]

theorem ground_call_extension (f x : Code n) (a b : Build n) (c : Code n)
    (ran : Yulang.I146.C698.Shared.Assembly.Higher.emitCall f x a = some (c,b)) :
    a.next ≤ b.next ∧ Prefix a.calls b.calls := by
  unfold Yulang.I146.C698.Shared.Assembly.Higher.emitCall at ran
  split at ran
  · simp only [Yulang.I146.C698.Shared.Assembly.Higher.reserve] at ran
    split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨Nat.le_succ _,⟨[_],rfl⟩⟩
    · cases ran
  · cases q : Yulang.I146.C698.Shared.Assembly.Higher.declaredApply f x with
    | none => simp [q] at ran
    | some answer =>
      simp [q] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨Nat.le_refl _,prefix_refl _⟩

theorem add_call_extends (f x : Code n) (a b : State n) (v : Code n)
    (w : Well a) (ran : addCall f x a = some (v,b)) : Ext a b := by
  unfold addCall at ran
  split at ran
  · rename_i _ j shape
    split at ran
    · rename_i ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have active := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1
      refine ⟨?_,rfl,prefix_refl _,⟨[_],rfl⟩,⟨?_,?_⟩⟩
      · exact Nat.le_succ _
      · intro k mk
        have old := w.1 k mk
        change k < a.internal.next + 1
        omega
      · intro c mem
        rcases List.mem_append.mp mem with old|newer
        · exact w.2 c old
        · obtain rfl := List.mem_singleton.mp newer
          exact ⟨j,active,rfl⟩
    · cases ran
  · cases out : Yulang.I146.C698.Shared.Assembly.Higher.emitCall f x a.internal with
    | none => simp [out] at ran
    | some pack =>
      obtain ⟨new,build⟩ := pack
      simp [out] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have obs := ground_call_extension f x a.internal build new out
      exact ⟨obs.1,rfl,obs.2,prefix_refl _,⟨fun j h => Nat.lt_of_lt_of_le (w.1 j h) obs.1,w.2⟩⟩

theorem opened_well (a : State n) (good : Well a) : Well (newFormal a).2 := by
  constructor
  · intro j h
    change j ∈ a.internal.next :: a.active at h
    change j < a.internal.next+1
    rcases List.mem_cons.mp h with rfl|old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (good.1 j old) (Nat.lt_succ_self _)
  · intro d holds
    obtain ⟨j,atJ,eq⟩ := good.2 d holds
    exact ⟨j,List.mem_cons_of_mem _ atJ,eq⟩

theorem closing_restores (policy : ClosePolicy n) (a middle after : State n)
    (body result : Code n) (ticket : Nat) (start : Well a)
    (process : Ext (newFormal a).2 middle)
    (got : closeFormal policy a.internal.next ticket body middle = some (result,after)) :
    Ext a after := by
  have stk : middle.active = a.internal.next :: a.active := process.active
  have scalls : Prefix a.internal.calls middle.internal.calls := process.calls
  have sdemands : Prefix a.localDemands middle.localDemands := process.demands
  have mono : a.internal.next+1 ≤ middle.internal.next := process.next
  by_cases good : noDemandMentions a.internal.next (middle.internal.calls ++
      (withheld a.internal.next middle.localDemands).map Demand.call) = true
  · cases work : policy a.internal.next (owned a.internal.next middle.localDemands) body with
    | none => simp [closeFormal,stk,good,work] at got
    | some ret =>
      simp [closeFormal,stk,good,work] at got
      obtain ⟨rfl,rfl⟩ := got
      refine ⟨by (change a.internal.next ≤ middle.internal.next; omega),rfl,scalls,?_ ,⟨?_,?_⟩⟩
      · obtain ⟨tail,e⟩ := sdemands
        refine ⟨withheld a.internal.next tail,?_⟩
        change withheld a.internal.next middle.localDemands = _
        rw [e,withheld_append,prior_head_saved]
        intro c old same
        obtain ⟨j,hj,eq⟩ := start.2 c old
        have before := start.1 j hj
        have eqj : j = a.internal.next := DemandTarget.formal.inj (eq.symm.trans same)
        omega
      · intro j hj
        exact Nat.lt_of_lt_of_le (start.1 j hj) (Nat.le_trans (Nat.le_succ _) mono)
      · intro c belongs
        have ⟨was,no⟩ := (withheld_iff a.internal.next middle.localDemands c).mp belongs
        obtain ⟨j,hj,eq⟩ := process.well.2 c was
        rw [stk] at hj
        rcases List.mem_cons.mp hj with rfl|tail
        · exact False.elim (no eq)
        · exact ⟨j,tail,eq⟩
  · simp [closeFormal,stk,good] at got

end Yulang.I146.C699.Local.Higher
