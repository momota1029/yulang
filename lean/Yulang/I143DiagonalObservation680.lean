import Yulang.I143AxisDichotomy680

/-! At one fixed depth/rank, the exact argument observations of the
whole repeated-axis response family encode equality of two tag indices.
In contrast each concrete finite approximation can distinguish its
argument's input and output only through finitely many independent
head tests. This is a representability limit, not a claim that a
principal symbolic scheme cannot exist. -/
namespace Yulang.I143.C680.DiagonalObservation
open Yulang.I143.C679
open NoFiniteProbes (tagged inner varying tagged_exact)
open Common (Ty Row)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)

abbrev FTy := CommonFinite.Ty Row
def env (t : FTy) : CommonFinite.Environment Row := ⟨fun _ => t,fun _ => []⟩

def observedTag (i : Nat) : FTy := Common.observeTy 1 (tagged i)

def question (i j : Nat) : FTy := .arrow (observedTag i) Common.rowEmpty (observedTag j) Common.rowEmpty

def sees (result : FTy) (i j : Nat) : Prop :=
  ProbeAt Common.rowLe 2 (env (question i j)) result (.arrowArgument 0)

def ideal (i j : Nat) : Prop :=
  ∃ a : Ty, sees (Common.observeTy 3 (varying a)) i j

private theorem tag_invariant (t : FTy) (i : Nat) (e e' : CommonFinite.Environment Row)
    (p p' : FTy → FTy → Prop) (mask : List Nat) :
    MaskedProbeStep Common.rowLe e p mask t (.variant i .trivial) ↔
      MaskedProbeStep Common.rowLe e' p' mask t (.variant i .trivial) := by
  induction t generalizing mask <;> simp_all [MaskedProbeStep]

private theorem tag_rank (t : FTy) (i l r : Nat) (e e' : CommonFinite.Environment Row) :
    ProbeAt Common.rowLe l e t (.variant i .trivial) ↔
      ProbeAt Common.rowLe r e' t (.variant i .trivial) := by
  cases l <;> cases r <;> exact tag_invariant _ _ _ _ _ _ _

theorem ideal_exact (i j : Nat) : ideal i j ↔ i = j := by
  constructor
  · rintro ⟨a,seen⟩
    change ∀ e o, ProbeAt Common.rowLe 1 e (Common.observeTy 2 (inner a)) o →
      ProbeAt Common.rowLe 1 e (question i j) o at seen
    let e := env (Common.observeTy 1 a)
    have gather : ProbeAt Common.rowLe 1 e (Common.observeTy 2 (inner a)) (.arrowArgument 0) := by
      change ∀ next obs, ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs →
        ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs
      exact fun _ _ h => h
    have inputSeen := seen e (.arrowArgument 0) gather
    change ∀ next obs, ProbeAt Common.rowLe 0 next (observedTag i) obs →
      ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs at inputSeen
    have tagA := inputSeen (env .top) (.variant i .trivial) ((tagged_exact _ _).mpr rfl)
    have tagA' := (tag_rank _ _ 0 1 (env .top) (env .top)).mp tagA
    have resultSeen := seen (env .top) (.arrowResult (.variant i .trivial)) tagA'
    change ProbeAt Common.rowLe 1 (env .top) (observedTag j) (.variant i .trivial) at resultSeen
    exact (tagged_exact _ _).mp ((tag_rank _ _ 1 0 _ _).mp resultSeen)
  · rintro rfl
    refine ⟨tagged i,?_⟩
    change ∀ e obs, ProbeAt Common.rowLe 1 e (question i i) obs →
      ProbeAt Common.rowLe 1 e (question i i) obs
    exact fun _ _ h => h

/-- The arrow comparison against any fixed target combines independently
observed argument and result data. Neither the target nor its observation
context is restricted to an arrow-headed type. -/
theorem cross_at (rank : Nat) (a b c d target : FTy) (ri ro : Row)
    (first : ProducerLeAt Common.rowLe rank (.arrow a ri b ro) target)
    (last : ProducerLeAt Common.rowLe rank (.arrow c ri d ro) target) :
    ProducerLeAt Common.rowLe rank (.arrow a ri d ro) target := by
  apply (producerLeAt_iff_probe rank _ _).mpr
  intro e obs demand
  have l := (producerLeAt_iff_probe rank _ _).mp first e obs demand
  have r := (producerLeAt_iff_probe rank _ _).mp last e obs demand
  cases rank <;> cases obs <;> first | exact l | exact r

/-- Only these finitely many types may be queried as input targets by
an outer argument observation. In particular result slots and rows
are not consulted for this observation. -/
def domains : FTy → List FTy
  | .arrow a _ _ _ => [a]
  | .union a b | .inter a b => domains a ++ domains b
  | .mask _ a => domains a
  | _ => []

def belowAt (actual expected : FTy) : Prop :=
  ∀ next obs, ProbeAt Common.rowLe 1 next expected obs → ProbeAt Common.rowLe 1 next actual obs

theorem domains_mono (t p q : FTy) (mask : List Nat)
    (known : ∀ a ∈ domains t, belowAt p a → belowAt q a) :
    MaskedProbeStep Common.rowLe (env p) belowAt mask t (.arrowArgument 0) →
      MaskedProbeStep Common.rowLe (env q) belowAt mask t (.arrowArgument 0) := by
  induction t generalizing mask with
  | arrow a ri b ro =>
    exact known a (by simp [domains])
  | union a b ha hb =>
    intro accepted
    exact ⟨ha _ (fun d m => known d (List.mem_append_left _ m)) accepted.1,
      hb _ (fun d m => known d (List.mem_append_right _ m)) accepted.2⟩
  | inter a b ha hb =>
    intro accepted
    exact accepted.elim
      (fun h => Or.inl (ha _ (fun d m => known d (List.mem_append_left _ m)) h))
      (fun h => Or.inr (hb _ (fun d m => known d (List.mem_append_right _ m)) h))
  | mask more body ih => exact ih _ known
  | _ => exact id

private def frequent (S : Nat → Prop) : Prop := ∀ n, ∃ i ≥ n, S i

private theorem split_frequent (S P : Nat → Prop) (enough : frequent S) :
    frequent (fun n => S n ∧ P n) ∨ frequent (fun n => S n ∧ ¬ P n) := by
  classical
  by_cases hit : frequent (fun n => S n ∧ P n)
  · exact Or.inl hit
  · apply Or.inr
    unfold frequent at hit ⊢
    obtain ⟨cut,none⟩ := Classical.not_forall.mp hit
    intro n
    obtain ⟨i,above,h⟩ := enough (max cut n)
    have after := Nat.le_trans (Nat.le_max_left _ _) above
    exact ⟨i,Nat.le_trans (Nat.le_max_right _ _) above,h,fun p => none ⟨i,after,h,p⟩⟩

private theorem same_profile {ι : Type} (checks : List ι) (bit : Nat → ι → Prop)
    (S : Nat → Prop) (enough : frequent S) :
    ∃ i j, i ≠ j ∧ S i ∧ S j ∧ ∀ a ∈ checks, bit i a ↔ bit j a := by
  induction checks generalizing S with
  | nil =>
    obtain ⟨i,_,hi⟩ := enough 0
    obtain ⟨j,above,hj⟩ := enough (i+1)
    exact ⟨i,j,Nat.ne_of_lt (Nat.lt_of_succ_le above),hi,hj,by simp⟩
  | cons head rest ih =>
    rcases split_frequent S (fun i => bit i head) enough with yes | no
    · obtain ⟨i,j,d,a,b,eq⟩ := ih _ yes
      refine ⟨i,j,d,a.1,b.1,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | m
      · exact iff_of_true a.2 b.2
      · exact eq v m
    · obtain ⟨i,j,d,a,b,eq⟩ := ih _ no
      refine ⟨i,j,d,a.1,b.1,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | m
      · exact iff_of_false a.2 b.2
      · exact eq v m

/-- Every concrete finite output observation that accepts all matching tag
pairs also accepts a mismatched pair. This is constructive at the level
of finite support, using only classical logic to choose a repeated profile. -/
theorem finite_cross (result : FTy) (accept : ∀ i, sees result i i) :
    ∃ i j, i ≠ j ∧ sees result i j := by
  obtain ⟨i,j,d,_,_,eq⟩ := same_profile (domains result)
    (fun i a => belowAt (question i i) a) (fun _ => True) (fun n => ⟨n,Nat.le_refl _,trivial⟩)
  refine ⟨i,j,d,?_⟩
  apply domains_mono result (question i i) (question i j) []
  · intro a found first
    have last := (eq a found).mp first
    have f := (producerLeAt_iff_probe 1 _ _).mpr first
    have l := (producerLeAt_iff_probe 1 _ _).mpr last
    exact (producerLeAt_iff_probe 1 _ _).mp
      (cross_at 1 (observedTag i) (observedTag i) (observedTag j) (observedTag j)
        a Common.rowEmpty Common.rowEmpty f l)
  · exact accept i

theorem no_finite_exact_observation (result : FTy) :
    ¬ ∀ i j, sees result i j ↔ ideal i j := by
  intro exactProfile
  have diag i := (exactProfile i i).mpr ((ideal_exact i i).mpr rfl)
  obtain ⟨i,j,h,off⟩ := finite_cross result diag
  exact h ((ideal_exact _ _).mp ((exactProfile i j).mp off))

/-- Taking depth three of any concrete Common type gives a finite type,
whether it is a finite tree or a closed regular block. Thus an exact
observation union for the nested response family cannot be represented
by one concrete Common type. We do not claim anything about least
upper bounds in the restricted carrier or principal symbolic schemes. -/
theorem no_concrete_exact_observation (result : Ty) :
    ¬ ∀ i j, sees (Common.observeTy 3 result) i j ↔ ideal i j :=
  no_finite_exact_observation _

end Yulang.I143.C680.DiagonalObservation
