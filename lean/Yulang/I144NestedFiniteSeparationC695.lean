import Yulang.I144NestedFiniteKeyC695

namespace Yulang.I144.C695.NestedFinite
open CommonFinite

def caps : List Common.Ty → CommonFinite.Ty Common.Row
  | [] => .top
  | x::xs => .inter (Common.observeTy 4 (inner x)) (caps xs)

def target : List Common.Ty → Common.Ty
  | [] => .bottom
  | x::xs => .union (t x) (target xs)

theorem probe_meet (w : Environment Common.Row) (a b : CommonFinite.Ty Common.Row)
    (q : Observation Common.Row) : Probe 5 w (.inter a b) q ↔ Probe 5 w a q ∨ Probe 5 w b q := by
  cases q <;> simp [Probe,ProbeAt,ProbeStep,MaskedProbeStep]

theorem into_caps (xs : List Common.Ty) (x : Common.Ty) (hit : x ∈ xs)
    (w : Environment Common.Row) (q : Observation Common.Row)
    (proof : Probe 5 w (Common.observeTy 4 (inner x)) q) : Probe 5 w (caps xs) q := by
  induction xs with
  | nil => contradiction
  | cons h xs ih =>
    change Probe 5 w (.inter (Common.observeTy 4 (inner h)) (caps xs)) q
    apply (probe_meet w _ _ q).mpr
    rcases List.mem_cons.mp hit with rfl | upper
    · exact Or.inl proof
    · exact Or.inr (ih upper)

theorem inner_probe_is_key (actual sample : Common.Ty) :
    Probe 5 (env (packed actual)) (Common.observeTy 4 (inner sample)) (.arrowArgument 0) ↔
      key actual sample := Iff.rfl

theorem cap_argument (actual : Common.Ty) (xs : List Common.Ty) :
    Probe 5 (env (packed actual)) (caps xs) (.arrowArgument 0) ↔
      ∃ x ∈ xs, key actual x := by
  induction xs with
  | nil => simp [caps,Probe,ProbeAt,ProbeStep,MaskedProbeStep]
  | cons h xs ih =>
    change Probe 5 (env (packed actual)) (.inter (Common.observeTy 4 (inner h)) (caps xs)) _ ↔ _
    rw [probe_meet,inner_probe_is_key,ih]
    constructor
    · rintro (head | ⟨x,hit,good⟩)
      · exact ⟨h,List.mem_cons_self,head⟩
      · exact ⟨x,List.mem_cons_of_mem _ hit,good⟩
    · rintro ⟨x,hit,good⟩
      rcases List.mem_cons.mp hit with rfl | rest
      · exact Or.inl good
      · exact Or.inr ⟨x,rest,good⟩

theorem target_includes_sample (xs : List Common.Ty) (sample : Common.Ty)
    (mem : sample ∈ xs) : Common.Subtype (t sample) (target xs) := by
  induction xs with
  | nil => contradiction
  | cons head xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact fun _ => producerLe_union_left _ _
    · exact Common.subtype_trans (ih h) (fun _ => producerLe_union_right _ _)

theorem target_observed (xs : List Common.Ty) (w : Environment Common.Row) (q : Observation Common.Row)
    (all : ∀ x ∈ xs, Probe 6 w (Common.observeTy 5 (t x)) q) :
    Probe 6 w (Common.observeTy 5 (target xs)) q := by
  induction xs with
  | nil => cases q <;> simp [target,Probe,Common.observeTy,CommonSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep]
  | cons x xs ih =>
    change ProbeAt Common.rowLe 6 w
      (.union (Common.observeTy 5 (t x)) (Common.observeTy 5 (target xs))) q
    exact (probeAt_union 6 _ _ _).mpr ⟨all _ List.mem_cons_self,
      ih fun b hit => all b (List.mem_cons_of_mem _ hit)⟩

theorem not_below_target (xs : List Common.Ty) (actual : Common.Ty)
    (avoid : ∀ sample ∈ xs, ¬ key actual sample) :
    ¬ Common.Subtype (t actual) (target xs) := by
  intro bad
  let q : Observation Common.Row := .arrowArgument 0
  let w := env (caps xs)
  have targetHas : Probe 6 w (Common.observeTy 5 (target xs)) q := by
    apply target_observed xs w q
    intro x hit
    change ∀ next obs, Probe 5 next (Common.observeTy 4 (inner x)) obs →
      Probe 5 next (caps xs) obs
    exact fun next obs proof => into_caps xs x hit next obs proof
  have sourceHas := (producerLe_iff_probe _ _).mp (bad 5) 6 w q targetHas
  change ∀ next obs, Probe 5 next (Common.observeTy 4 (inner actual)) obs →
    Probe 5 next (caps xs) obs at sourceHas
  have yes : Probe 5 (env (packed actual)) (Common.observeTy 4 (inner actual)) q :=
    (inner_probe_is_key actual actual).mpr (fun _ _ h => h)
  obtain ⟨x,hit,wrong⟩ := (cap_argument actual xs).mp (sourceHas _ q yes)
  exact avoid x hit wrong

theorem no_finite_common_target_cover (samples : List Common.Ty) :
    (∀ x ∈ samples, Common.Subtype (t x) (target samples)) ∧
    ∃ fresh : Nat, ¬ Common.Subtype (t (tag fresh)) (target samples) := by
  obtain ⟨k,hk⟩ := a_fresh_tag samples
  exact ⟨target_includes_sample samples,⟨k,not_below_target samples (tag k) hk⟩⟩

end Yulang.I144.C695.NestedFinite
