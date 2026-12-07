import Yulang.I143ArrowJoin679

/-! Against blindly adding more concrete tests for a deeper alternating
arrow. This is a finite-probe lower bound in the existing type order,
not a restriction on symbolic elimination or the general solver. -/
namespace Yulang.I143.C679.NoFiniteProbes

open Common (Ty Subtype arrow)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)
open Yulang.I143.C678.PairTreeExtrema (imageJoin imageJoin_le)

def edge (a b : Ty) : Ty := arrow a Common.rowEmpty b Common.rowEmpty
def inner (a : Ty) : Ty := edge a a
def varying (a : Ty) : Ty := edge (inner a) a
def outer (a : Ty) : Ty := edge (varying a) (.base .unit)
def tagged (n : Nat) : Ty := Common.variant n (.base .bool)
private def env (t : CommonFinite.Ty Common.Row) : CommonFinite.Environment Common.Row :=
  ⟨fun _ => t,fun _ => []⟩

/-- A root tag with trivial payload does not look at arrow arguments,
environments, masks of record fields, or the rank of type probes. -/
private theorem trivial_tag_neutral (x : CommonFinite.Ty Common.Row) (k : Nat)
    (env₁ env₂ : CommonFinite.Environment Common.Row)
    (a b : CommonFinite.Ty Common.Row → CommonFinite.Ty Common.Row → Prop)
    (hidden : List Nat) :
    MaskedProbeStep Common.rowLe env₁ a hidden x (.variant k .trivial) ↔
      MaskedProbeStep Common.rowLe env₂ b hidden x (.variant k .trivial) := by
  induction x generalizing hidden <;> simp_all [MaskedProbeStep]

private theorem tag_rank (x : CommonFinite.Ty Common.Row) (k : Nat)
    (i j : Nat) (e f : CommonFinite.Environment Common.Row) :
    ProbeAt Common.rowLe i e x (.variant k .trivial) ↔
      ProbeAt Common.rowLe j f x (.variant k .trivial) := by
  cases i <;> cases j <;> exact trivial_tag_neutral _ _ _ _ _ _ _

def seesTag (x : Ty) (k : Nat) : Prop :=
  ProbeAt Common.rowLe 0 (env .top) (Common.observeTy 1 x) (.variant k .trivial)

theorem tagged_exact (l k : Nat) : seesTag (tagged l) k ↔ k = l := by
  simp [seesTag,tagged,Common.variant,Common.observeTy,CommonSyntax.Layer.evalAt,
    CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep,eq_comm]

def onlyTag (x : Ty) (l : Nat) : Prop :=
  ∀ k, seesTag x k ↔ k = l

private theorem onlyTag_unique {x : Ty} {l k : Nat} (a : onlyTag x l) (b : onlyTag x k) :
    l = k :=
  (b l).mp ((a l).mpr rfl)

theorem fresh_tag (xs : List Ty) (minimum : Nat) :
    ∃ l ≥ minimum, ∀ a ∈ xs, ¬ onlyTag a l := by
  classical
  induction xs generalizing minimum with
  | nil => exact ⟨minimum,Nat.le_refl _,by simp⟩
  | cons a xs ih =>
    by_cases yes : ∃ l, onlyTag a l
    · obtain ⟨k,hk⟩ := yes
      obtain ⟨l,above,new⟩ := ih (max minimum (k+1))
      refine ⟨l,Nat.le_trans (Nat.le_max_left _ _) above,?_⟩
      intro b hb has
      rcases List.mem_cons.mp hb with rfl | h
      · have lt := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right _ _) above)
        exact (Nat.ne_of_lt lt) (onlyTag_unique hk has)
      · exact new _ h has
    · obtain ⟨l,above,new⟩ := ih minimum
      refine ⟨l,above,?_⟩
      intro b hb has
      rcases List.mem_cons.mp hb with rfl | h
      · exact yes ⟨l,has⟩
      · exact new _ h has

/-- At depth two and rank one, comparison between identity arrows
already forces their visible root tag profiles to be the same. -/
theorem inner_rank_forces_tag (a : Ty) (l : Nat)
    (below : ∀ e obs, ProbeAt Common.rowLe 1 e (Common.observeTy 2 (inner a)) obs →
      ProbeAt Common.rowLe 1 e (Common.observeTy 2 (inner (tagged l))) obs) :
    onlyTag a l := by
  intro k
  constructor
  · intro seen
    have seen1 := (tag_rank (Common.observeTy 1 a) k 0 1 (env .top) (env .top)).mp seen
    have result := below (env .top) (.arrowResult (.variant k .trivial)) seen1
    change ProbeAt Common.rowLe 1 (env .top) (Common.observeTy 1 (tagged l))
      (.variant k .trivial) at result
    exact (tagged_exact _ _).mp ((tag_rank _ _ 1 0 _ _).mp result)
  · intro same
    let e := env (Common.observeTy 1 a)
    have invariant :
        ProbeAt Common.rowLe 1 e (Common.observeTy 2 (inner a)) (.arrowArgument 0) := by
      change ∀ next obs, ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs →
        ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs
      exact fun _ _ h => h
    have arg := below e (.arrowArgument 0) invariant
    change ∀ next obs, ProbeAt Common.rowLe 0 next (Common.observeTy 1 (tagged l)) obs →
      ProbeAt Common.rowLe 0 next (Common.observeTy 1 a) obs at arg
    exact arg (env .top) (.variant k .trivial) ((tagged_exact _ _).mpr same)

private theorem meet_probe {ι : Type} (f : ι → Ty) (first : ι) (more : List ι)
    (depth rank : Nat) (e : CommonFinite.Environment Common.Row)
    (obs : CommonFinite.Observation Common.Row) :
    ProbeAt Common.rowLe rank e (Common.observeTy depth (ArrowJoin.meet f first more)) obs ↔
      ∃ i ∈ first :: more, ProbeAt Common.rowLe rank e (Common.observeTy depth (f i)) obs := by
  induction more generalizing first with
  | nil => simp [ArrowJoin.meet]
  | cons i more ih =>
    have h : ProbeAt Common.rowLe rank e
        (Common.observeTy depth (.inter (f first) (ArrowJoin.meet f i more))) obs ↔
      ProbeAt Common.rowLe rank e (Common.observeTy depth (f first)) obs ∨
      ProbeAt Common.rowLe rank e (Common.observeTy depth (ArrowJoin.meet f i more)) obs := by
      cases rank <;> cases obs <;> simp [Common.observeTy,CommonSyntax.Layer.evalAt,
        ProbeAt,ProbeStep]
    exact h.trans ((or_congr Iff.rfl (ih i)).trans (by simp only [List.mem_cons,or_and_right,
      exists_or,exists_eq_left]))

theorem not_lower_envelope (first : Ty) (more : List Ty) (l : Nat)
    (fresh : ∀ a ∈ first :: more, ¬ onlyTag a l) :
    ¬ Subtype (ArrowJoin.meet varying first more) (varying (tagged l)) := by
  intro h
  let e := env (Common.observeTy 2 (inner (tagged l)))
  have target : ProbeAt Common.rowLe 2 e (Common.observeTy 3 (varying (tagged l))) (.arrowArgument 0) := by
    change ∀ next obs, ProbeAt Common.rowLe 1 next (Common.observeTy 2 (inner (tagged l))) obs →
      ProbeAt Common.rowLe 1 next (Common.observeTy 2 (inner (tagged l))) obs
    exact fun _ _ held => held
  have observed := (CommonFinite.producerLe_iff_probe _ _).mp (h 3) 2 e _ target
  obtain ⟨a,member,probe⟩ := (meet_probe varying first more 3 2 e (.arrowArgument 0)).mp observed
  exact fresh a member (inner_rank_forces_tag a l probe)

/-- Fixed captured continuation data does not change the obstruction. -/
def outerWith (incoming outgoing : Common.Row) (result a : Ty) : Ty :=
  arrow (varying a) incoming result outgoing

/-- No nonempty finite list of concrete type assignments is a complete
uniform upper test for this *one* nested shape. For any chosen list, its
own join is an upper bound of all sampled results but fails at a fresh
tag assignment. This does not rule out a symbolic representation. -/
theorem no_fixed_finite_sample_with (incoming outgoing : Common.Row) (result first : Ty) (more : List Ty) :
    ∃ bound : Ty,
      (∀ a ∈ first :: more, Subtype (outerWith incoming outgoing result a) bound) ∧
        ∃ l : Nat, ¬ Subtype (outerWith incoming outgoing result (tagged l)) bound := by
  let f := outerWith incoming outgoing result
  let bound := imageJoin f first more
  obtain ⟨l,_,fresh⟩ := fresh_tag (first :: more) 0
  refine ⟨bound,(imageJoin_le f first more bound).mp (Common.subtype_refl bound),l,?_⟩
  intro up
  have g := ArrowJoin.join varying (fun _ => result) incoming outgoing first more
  have h := Common.subtype_trans up g.1
  exact not_lower_envelope first more l fresh ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h).1

theorem no_fixed_finite_sample (first : Ty) (more : List Ty) :
    ∃ bound : Ty,
      (∀ a ∈ first :: more, Subtype (outer a) bound) ∧ ∃ l : Nat, ¬ Subtype (outer (tagged l)) bound :=
  no_fixed_finite_sample_with Common.rowEmpty Common.rowEmpty (.base .unit) first more

end Yulang.I143.C679.NoFiniteProbes
