import Yulang.I143NestedEnvelope682

/-! Arbitrary finite flat required-field patterns. The component type
can itself be a mixed-variance nested envelope template. -/
namespace Yulang.I143.C682.FlatRecord

open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open CovariantChannels (E O)
open C681.AdaptiveTags (tags next next_fresh)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)

def flat (payload : Nat → T) : List Nat → T
  | [] => .emptyRecord
  | label :: more => .record label (payload label) (flat payload more)

theorem field_mask (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (mask : List Nat) (o : O) :
    MaskedProbeAt rowLe r e mask (flat payload ls) (.field l o) ↔
      (l ∈ ls ∧ l ∉ mask) ∧ ProbeAt rowLe r e (payload l) o := by
  induction ls with
  | nil => cases r <;> simp [flat,MaskedProbeAt,MaskedProbeStep]
  | cons k ks ih =>
    by_cases here : l = k ∧ k ∉ mask
    · obtain ⟨rfl,abs⟩ := here
      cases r <;> simp [flat,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,abs]
    · have eq : (l ∈ k :: ks ∧ l ∉ mask) ↔ l ∈ ks ∧ l ∉ mask := by
        constructor
        · rintro ⟨m,abs⟩
          exact ⟨(List.mem_cons.mp m).resolve_left (fun h => here ⟨h,h ▸ abs⟩),abs⟩
        · rintro ⟨m,abs⟩
          exact ⟨List.mem_cons_of_mem _ m,abs⟩
      rw [eq,← ih]
      cases r <;> simp [flat,MaskedProbeAt,MaskedProbeStep,here]

theorem optional_mask (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (mask : List Nat) (o : O) :
    MaskedProbeAt rowLe r e mask (flat payload ls) (.optional l o) ↔
      ((l ∈ ls ∧ l ∉ mask) ∧ ProbeAt rowLe r e (payload l) o) ∨ o = .trivial := by
  induction ls with
  | nil => cases r <;> simp [flat,MaskedProbeAt,MaskedProbeStep]
  | cons k ks ih =>
    by_cases here : l = k ∧ k ∉ mask
    · obtain ⟨rfl,abs⟩ := here
      suffices step : MaskedProbeAt rowLe r e mask (flat payload (l :: ks)) (.optional l o) ↔
          ProbeAt rowLe r e (payload l) o by
        rw [step]
        exact ⟨fun h => Or.inl ⟨⟨List.mem_cons_self,abs⟩,h⟩,
          fun h => h.elim And.right (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _)⟩
      cases r <;> simp [flat,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,abs]
    · have eq : (l ∈ k :: ks ∧ l ∉ mask) ↔ l ∈ ks ∧ l ∉ mask := by
        constructor
        · rintro ⟨m,abs⟩
          exact ⟨(List.mem_cons.mp m).resolve_left (fun h => here ⟨h,h ▸ abs⟩),abs⟩
        · rintro ⟨m,abs⟩
          exact ⟨List.mem_cons_of_mem _ m,abs⟩
      rw [eq]
      have step : MaskedProbeAt rowLe r e mask (flat payload (k :: ks)) (.optional l o) ↔
          MaskedProbeAt rowLe r e mask (flat payload ks) (.optional l o) ∨ o = .trivial := by
        cases r <;> simp only [flat,MaskedProbeAt,MaskedProbeStep,here,↓reduceIte]
      simpa only [or_assoc,or_self] using (step.trans (or_congr ih Iff.rfl))

theorem field (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (flat payload ls) (.field l o) ↔ l ∈ ls ∧ ProbeAt rowLe r e (payload l) o := by
  have a := field_mask payload ls l r e [] o
  simp only [List.not_mem_nil,not_false_eq_true,and_true] at a
  cases r <;> exact a

theorem optional (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (flat payload ls) (.optional l o) ↔
      (l ∈ ls ∧ ProbeAt rowLe r e (payload l) o) ∨ o = .trivial := by
  have a := optional_mask payload ls l r e [] o
  simp only [List.not_mem_nil,not_false_eq_true,and_true] at a
  cases r <;> exact a

theorem present (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (opt : Bool) (o : O)
    (mem : l ∈ ls) :
    ProbeAt rowLe r e (flat payload ls) (FieldChannels.wrap opt l o) ↔ ProbeAt rowLe r e (payload l) o := by
  cases opt
  · exact (field payload ls l r e o).trans ⟨And.right,fun h => ⟨mem,h⟩⟩
  · exact (optional payload ls l r e o).trans ⟨fun h => h.elim And.right
        (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _),fun h => Or.inl ⟨mem,h⟩⟩

theorem absent (a b : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (opt : Bool) (o : O)
    (mem : l ∉ ls) :
    ProbeAt rowLe r e (flat a ls) (FieldChannels.wrap opt l o) ↔
      ProbeAt rowLe r e (flat b ls) (FieldChannels.wrap opt l o) := by
  cases opt
  · change ProbeAt rowLe r e (flat a ls) (.field l o) ↔ ProbeAt rowLe r e (flat b ls) (.field l o)
    rw [field,field]
    simp [mem]
  · change ProbeAt rowLe r e (flat a ls) (.optional l o) ↔ ProbeAt rowLe r e (flat b ls) (.optional l o)
    rw [optional,optional]
    simp [mem]

theorem other (a b : Nat → T) (ls : List Nat) (r : Nat) (e : E) (o : O)
    (off : ∀ opt l p, o ≠ FieldChannels.wrap opt l p) :
    ProbeAt rowLe r e (flat a ls) o ↔ ProbeAt rowLe r e (flat b ls) o := by
  cases o <;> try (cases ls <;> cases r <;> rfl)
  case field l p => exact False.elim (off false l p rfl)
  case optional l p => exact False.elim (off true l p rfl)

private theorem classify (o : O) : (∃ opt l p, o = FieldChannels.wrap opt l p) ∨
    ∀ opt l p, o ≠ FieldChannels.wrap opt l p :=
  (Classical.em _).elim Or.inl (fun hn => Or.inr (fun opt l p h => hn ⟨opt,l,p,h⟩))

theorem target (Q : T) (p : Nat → T) (ls : List Nat) (r : Nat) :
    ProducerLeAt rowLe r Q (flat p ls) ↔
      ProducerLeAt rowLe r Q (flat (fun _ => .top) ls) ∧
      ∀ l ∈ ls, ∀ opt, ProducerLeAt rowLe r (FieldChannels.view l Q opt) (p l) := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have test (l : Nat) (m : l ∈ ls) (opt : Bool) :=
      (FieldChannels.view_exact l Q (p l) r opt).mp (fun e o a =>
        probe e _ ((present p ls l r e opt o m).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l m opt => (test l m opt).2⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · have pass := (present (fun _ => .top) ls l r e opt k m).mp seen
        have eq : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
        subst k
        exact (FieldChannels.view_exact l Q (p l) r opt).mpr (test l m opt) e .trivial
          (CommonFinite.probeAt_trivial _ _)
      · exact probe e _ ((absent _ _ ls l r e opt k m).mp seen)
    · exact probe e o ((other _ _ ls r e o off).mp seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (l : Nat) (m : l ∈ ls) (opt : Bool) : FieldChannels.parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((FieldChannels.view_probe l Q r e opt .trivial).mp
        (probe e _ ((present (fun _ => .top) ls l r e opt .trivial m).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (FieldChannels.view_exact l Q (p l) r opt).mpr ⟨gate l m opt,agree l m opt⟩ e k
          ((present p ls l r e opt k m).mp seen)
      · exact probe e _ ((absent _ _ ls l r e opt k m).mp seen)
    · exact probe e o ((other _ _ ls r e o off).mp seen)

theorem source (Q : T) (p : Nat → T) (ls : List Nat) (r : Nat) :
    ProducerLeAt rowLe r (flat p ls) Q ↔
      ProducerLeAt rowLe r (flat (fun _ => .bottom) ls) Q ∧
      ∀ l ∈ ls, ∀ opt, FieldChannels.demand l Q (p l) r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l m opt =>
      (FieldChannels.demand_exact l Q (p l) r opt).mp (fun e o seen =>
        (present p ls l r e opt o m).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (present _ ls l r e opt k m).mpr (CommonFinite.probeAt_bottom _ _)
      · exact (absent _ _ ls l r e opt k m).mp (probe e _ seen)
    · exact (other _ _ ls r e o off).mp (probe e o seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (present _ ls l r e opt k m).mpr
          ((FieldChannels.demand_exact l Q (p l) r opt).mpr (agree l m opt) e k seen)
      · exact (absent _ _ ls l r e opt k m).mp (probe e _ seen)
    · exact (other _ _ ls r e o off).mp (probe e o seen)

def concrete (payload : Nat → Ty) : List Nat → Ty
  | [] => Common.emptyRecord
  | l :: ls => Common.record l (payload l) (concrete payload ls)

theorem observe_zero (payload : Nat → Ty) (ls : List Nat) :
    Common.observeTy 0 (concrete payload ls) = flat (fun _ => .bottom) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change CommonFinite.Ty.record l .bottom (Common.observeTy 0 (concrete payload ls)) = _
    exact congrArg (CommonFinite.Ty.record l .bottom) ih

theorem observe_succ (d : Nat) (payload : Nat → Ty) (ls : List Nat) :
    Common.observeTy (d+1) (concrete payload ls) = flat (fun l => Common.observeTy d (payload l)) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change CommonFinite.Ty.record l (Common.observeTy d (payload l)) (Common.observeTy (d+1) (concrete payload ls)) = _
    exact congrArg (CommonFinite.Ty.record l (Common.observeTy d (payload l))) ih

variable {ι : Type}

theorem finite_replace (shape : Nat → NestedEnvelope.Template ι) (ls : List Nat)
    (Q : T) (depth rank i : Nat) (fresh : i ∉ tags Q) :
    (ProducerLeAt rowLe rank Q
        (Common.observeTy depth (concrete (fun l => NestedEnvelope.eval (fun _ => C679.NoFiniteProbes.tagged i) (shape l)) ls)) →
      ProducerLeAt rowLe rank Q (Common.observeTy depth (concrete (fun l => NestedEnvelope.extreme false (shape l)) ls))) ∧
    (ProducerLeAt rowLe rank
        (Common.observeTy depth (concrete (fun l => NestedEnvelope.eval (fun _ => C679.NoFiniteProbes.tagged i) (shape l)) ls)) Q →
      ProducerLeAt rowLe rank (Common.observeTy depth (concrete (fun l => NestedEnvelope.extreme true (shape l)) ls)) Q) := by
  cases depth with
  | zero => simp only [observe_zero]; exact ⟨id,id⟩
  | succ d =>
    simp only [observe_succ]
    constructor
    · intro h
      obtain ⟨base,w⟩ := (target _ _ _ _).mp h
      exact (target _ _ _ _).mpr ⟨base,fun l mem opt =>
        (NestedEnvelope.finite (shape l) d rank _ i (fun m => fresh (FieldChannels.view_support l Q opt m))).1 (w l mem opt)⟩
    · intro h
      obtain ⟨base,w⟩ := (source _ _ _ _).mp h
      exact (source _ _ _ _).mpr ⟨base,fun l mem opt xs there =>
        (NestedEnvelope.finite (shape l) d rank _ i
          (fun m => fresh (union_support xs _ (FieldChannels.supports l Q [] opt xs there) m))).2
            (w l mem opt xs there)⟩

theorem concrete_mono (p q : Nat → Ty) (ls : List Nat)
    (all : ∀ l ∈ ls, Subtype (p l) (q l)) : Subtype (concrete p ls) (concrete q ls) := by
  induction ls with
  | nil => exact Common.subtype_refl _
  | cons l ls ih =>
    exact Common.common_record_mono l (all l List.mem_cons_self) (ih (fun k m => all k (List.mem_cons_of_mem _ m)))

theorem concrete_lower (shape : Nat → NestedEnvelope.Template ι) (ls : List Nat) (L : Ty) :
    (∀ e, Subtype L (concrete (fun l => NestedEnvelope.eval e (shape l)) ls)) ↔
      Subtype L (concrete (fun l => NestedEnvelope.extreme false (shape l)) ls) := by
  constructor
  · intro all d
    let Q := Common.observeTy d L
    let i := next (tags Q)
    have adapt := all (fun _ => C679.NoFiniteProbes.tagged i) d
    apply (CommonFinite.producerLe_iff_probe _ _).mpr
    intro rank
    exact (producerLeAt_iff_probe _ _ _).mp
      ((finite_replace shape ls Q d rank i (next_fresh _)).1
        ((producerLeAt_iff_probe _ _ _).mpr ((CommonFinite.producerLe_iff_probe _ _).mp adapt rank)))
  · intro bound e
    exact Common.subtype_trans bound (concrete_mono _ _ ls (fun l _ => (NestedEnvelope.brackets (shape l) e).1))

theorem concrete_upper (shape : Nat → NestedEnvelope.Template ι) (ls : List Nat) (U : Ty) :
    (∀ e, Subtype (concrete (fun l => NestedEnvelope.eval e (shape l)) ls) U) ↔
      Subtype (concrete (fun l => NestedEnvelope.extreme true (shape l)) ls) U := by
  constructor
  · intro all d
    let Q := Common.observeTy d U
    let i := next (tags Q)
    have adapt := all (fun _ => C679.NoFiniteProbes.tagged i) d
    apply (CommonFinite.producerLe_iff_probe _ _).mpr
    intro rank
    exact (producerLeAt_iff_probe _ _ _).mp
      ((finite_replace shape ls Q d rank i (next_fresh _)).2
        ((producerLeAt_iff_probe _ _ _).mpr ((CommonFinite.producerLe_iff_probe _ _).mp adapt rank)))
  · intro bound e
    exact Common.subtype_trans (concrete_mono _ _ ls (fun l _ => (NestedEnvelope.brackets (shape l) e).2)) bound

end Yulang.I143.C682.FlatRecord
