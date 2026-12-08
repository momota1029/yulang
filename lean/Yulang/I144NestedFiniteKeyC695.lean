import Yulang.I144ActualResumeControlsC695

/-! Padding the positive occurrence aligns the finite-depth and demand-rank
indices of both observations of an invariant type. -/
namespace Yulang.I144.C695.NestedFinite
open CommonFinite

def scalar : Common.Ty := .base .unit
def arrow (x : Common.Ty) : Common.Ty := Common.arrow x Common.rowEmpty scalar Common.rowEmpty
def e (x : Common.Ty) : Common.Ty := Common.pair (Common.variant 0 x) (arrow x)
def inner (x : Common.Ty) : Common.Ty := arrow (e x)
def t (x : Common.Ty) : Common.Ty := arrow (inner x)
def tag (j : Nat) : Common.Ty := Common.variant j scalar

def state (x : Common.Ty) : CommonFinite.Ty Common.Row := Common.observeTy 1 x
def packed (x : Common.Ty) : CommonFinite.Ty Common.Row := Common.observeTy 3 (e x)

def Probe (n : Nat) (env : Environment Common.Row) (type : CommonFinite.Ty Common.Row)
    (obs : Observation Common.Row) :=
  ProbeAt Common.rowLe n env type obs

def env (x : CommonFinite.Ty Common.Row) : Environment Common.Row := ⟨fun _ => x,fun _ => []⟩

/-- This is precisely what the arrow-argument observation of an inner
arrow checks, at fixed finite approximation and observation rank. -/
def key (actual sample : Common.Ty) : Prop :=
  ∀ w obs, Probe 4 w (packed sample) obs → Probe 4 w (packed actual) obs

theorem key_positive (actual sample : Common.Ty) (h : key actual sample) (w : Environment Common.Row)
    (q : Observation Common.Row) (yes : Probe 4 w (state sample) q) :
      Probe 4 w (state actual) q := by
  have input : Probe 4 w (packed sample) (.pairFirst (.variant 0 q)) := by
    change 0 = 0 ∧ Probe 4 w (state sample) q
    exact ⟨rfl,yes⟩
  have upper := h w (.pairFirst (.variant 0 q)) input
  change 0 = 0 ∧ Probe 4 w (state actual) q at upper
  exact upper.2

theorem key_negative (actual sample : Common.Ty) (h : key actual sample) (w : Environment Common.Row)
    (q : Observation Common.Row) (yes : Probe 3 w (state actual) q) :
      Probe 3 w (state sample) q := by
  have lower := h (env (state sample)) (.pairLast (.arrowArgument 0))
  change (∀ w q, Probe 3 w (state sample) q → Probe 3 w (state sample) q) →
      (∀ w q, Probe 3 w (state actual) q → Probe 3 w (state sample) q) at lower
  exact lower (fun _ _ ok => ok) w q yes

theorem masked_tag_independent (x : CommonFinite.Ty Common.Row) (j : Nat) (w w' : Environment Common.Row)
    (q q' : CommonFinite.Ty Common.Row → CommonFinite.Ty Common.Row → Prop)
    (hidden hidden' : List Nat) :
    MaskedProbeStep Common.rowLe w q hidden x (.variant j .trivial) ↔
      MaskedProbeStep Common.rowLe w' q' hidden' x (.variant j .trivial) := by
  induction x generalizing hidden hidden' with
  | union a b ia ib => exact and_congr (ia _ _) (ib _ _)
  | inter a b ia ib => exact or_congr (ia _ _) (ib _ _)
  | mask more a ih => exact ih _ _
  | _ => simp [MaskedProbeStep]

theorem tag_rank_independent (x : CommonFinite.Ty Common.Row) (j m n : Nat) (w : Environment Common.Row) :
    Probe m w x (.variant j .trivial) ↔ Probe n w x (.variant j .trivial) := by
  cases m <;> cases n <;> exact masked_tag_independent x j w w _ _ [] []

theorem tag_observation (rank j k : Nat) (w : Environment Common.Row) :
    Probe rank w (state (tag j)) (.variant k .trivial) ↔ k = j := by
  change ProbeAt Common.rowLe rank w (.variant j (.base .unit)) (.variant k .trivial) ↔ _
  cases rank <;> simp [ProbeAt,ProbeStep,MaskedProbeStep] <;> exact eq_comm

theorem unique_tag (sample : Common.Ty) (j k : Nat)
    (one : key (tag j) sample) (two : key (tag k) sample) : j = k := by
  let w := env .top
  have yes := (tag_observation 3 j j w).mpr rfl
  have shared := key_negative (tag j) sample one w (.variant j .trivial) yes
  have at4 := (tag_rank_independent (state sample) j 3 4 w).mp shared
  have found := key_positive (tag k) sample two w (.variant j .trivial) at4
  exact (tag_observation 4 k j w).mp found

noncomputable def selectedTag (sample : Common.Ty) : Nat := by
  classical
  exact if h : ∃ k, key (tag k) sample then Classical.choose h else 0

theorem seen_eq_selected (sample : Common.Ty) (j : Nat) (seen : key (tag j) sample) :
    j = selectedTag sample := by
  classical
  have h : ∃ k, key (tag k) sample := ⟨j,seen⟩
  unfold selectedTag
  rw [dite_eq_left h]
  exact unique_tag sample j (Classical.choose h) seen (Classical.choose_spec h)

private theorem le_sum_of_mem (xs : List Nat) (j : Nat) (m : j ∈ xs) : j ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl | hit
    · simp only [List.sum_cons]; exact Nat.le_add_right _ _
    · have yes := ih hit
      simp only [List.sum_cons]; omega

theorem a_fresh_tag (samples : List Common.Ty) :
    ∃ j, ∀ x ∈ samples, ¬ key (tag j) x := by
  classical
  let labels := samples.map selectedTag
  refine ⟨labels.sum+1,fun x mem seen => ?_⟩
  have bound := le_sum_of_mem labels (selectedTag x) (List.mem_map_of_mem mem)
  have same := seen_eq_selected x (labels.sum+1) seen
  omega

end Yulang.I144.C695.NestedFinite
