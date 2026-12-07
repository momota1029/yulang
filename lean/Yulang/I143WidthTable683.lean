import Yulang.I143FlatEnvelope683

/-! Arbitrary finite flat required-field patterns. The component type
can itself be a mixed-variance nested envelope template. -/
namespace Yulang.I143.C683.WidthTable

open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open Yulang.I143.C682
open C681.Rectangles (T)
open CovariantChannels (E O)
open C681.AdaptiveTags (tags next next_fresh)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)

def flat (closed : Bool) (payload : Nat → T) : List Nat → T
  | [] => if closed then .exactEmpty else .emptyRecord
  | label :: more => .record label (payload label) (flat closed payload more)

variable (closed : Bool)

def profile (ls : List Nat) (l : Nat) (hidden : List Nat) (p : Prop) (o : O) : Prop :=
  ((l ∈ ls ∧ l ∉ hidden) ∧ p) ∨ (closed = true ∧ l ∉ ls ∧ l ∉ hidden) ∨ o = .trivial

theorem field_mask (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (mask : List Nat) (o : O) :
    MaskedProbeAt rowLe r e mask (flat closed payload ls) (.field l o) ↔
      (l ∈ ls ∧ l ∉ mask) ∧ ProbeAt rowLe r e (payload l) o := by
  induction ls with
  | nil => cases closed <;> cases r <;> simp [flat,MaskedProbeAt,MaskedProbeStep]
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
    MaskedProbeAt rowLe r e mask (flat closed payload ls) (.optional l o) ↔
      profile closed ls l mask (ProbeAt rowLe r e (payload l) o) o := by
  induction ls with
  | nil => cases closed <;> cases r <;>
      simp [flat,profile,MaskedProbeAt,MaskedProbeStep]
  | cons k ks ih =>
    by_cases here : l = k ∧ k ∉ mask
    · obtain ⟨rfl,abs⟩ := here
      have step : MaskedProbeAt rowLe r e mask (flat closed payload (l :: ks)) (.optional l o) ↔
          ProbeAt rowLe r e (payload l) o := by
        cases r <;> simp [flat,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,abs]
      rw [step]
      simp only [profile,List.mem_cons_self,abs,not_false_eq_true,true_and,not_true_eq_false,false_and,false_or,and_false]
      exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _)⟩
    · have eq : (l ∈ k :: ks ∧ l ∉ mask) ↔ l ∈ ks ∧ l ∉ mask := by
        constructor
        · rintro ⟨m,abs⟩
          exact ⟨(List.mem_cons.mp m).resolve_left (fun h => here ⟨h,h ▸ abs⟩),abs⟩
        · rintro ⟨m,abs⟩
          exact ⟨List.mem_cons_of_mem _ m,abs⟩
      have missing : (l ∉ k :: ks ∧ l ∉ mask) ↔ l ∉ ks ∧ l ∉ mask := by
        constructor
        · exact fun h => ⟨fun m => h.1 (List.mem_cons_of_mem _ m),h.2⟩
        · rintro ⟨away,free⟩
          exact ⟨fun m => away ((eq.mp ⟨m,free⟩).1),free⟩
      have expand : profile closed (k::ks) l mask (ProbeAt rowLe r e (payload l) o) o =
          profile closed ks l mask (ProbeAt rowLe r e (payload l) o) o := by
        unfold profile
        rw [eq,missing]
      rw [expand]
      have step : MaskedProbeAt rowLe r e mask (flat closed payload (k :: ks)) (.optional l o) ↔
          MaskedProbeAt rowLe r e mask (flat closed payload ks) (.optional l o) ∨ o = .trivial := by
        cases r <;> simp only [flat,MaskedProbeAt,MaskedProbeStep,here,↓reduceIte]
      simpa only [profile,or_assoc,or_self] using (step.trans (or_congr ih Iff.rfl))

theorem field (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (flat closed payload ls) (.field l o) ↔ l ∈ ls ∧ ProbeAt rowLe r e (payload l) o := by
  have a := field_mask closed payload ls l r e [] o
  simp only [List.not_mem_nil,not_false_eq_true,and_true] at a
  cases r <;> exact a

theorem optional (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (flat closed payload ls) (.optional l o) ↔
      (l ∈ ls ∧ ProbeAt rowLe r e (payload l) o) ∨ (closed = true ∧ l ∉ ls) ∨ o = .trivial := by
  have a := optional_mask closed payload ls l r e [] o
  simp only [profile,List.not_mem_nil,not_false_eq_true,and_true] at a
  cases r <;> exact a

theorem present (payload : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (opt : Bool) (o : O)
    (mem : l ∈ ls) :
    ProbeAt rowLe r e (flat closed payload ls) (FieldChannels.wrap opt l o) ↔ ProbeAt rowLe r e (payload l) o := by
  cases opt
  · exact (field closed payload ls l r e o).trans ⟨And.right,fun h => ⟨mem,h⟩⟩
  · exact (optional closed payload ls l r e o).trans ⟨fun h => h.elim And.right
        (fun h => h.elim (fun no => False.elim (no.2 mem))
      (fun eq => eq ▸ CommonFinite.probeAt_trivial _ _)),fun h => Or.inl ⟨mem,h⟩⟩

theorem absent (a b : Nat → T) (ls : List Nat) (l r : Nat) (e : E) (opt : Bool) (o : O)
    (mem : l ∉ ls) :
    ProbeAt rowLe r e (flat closed a ls) (FieldChannels.wrap opt l o) ↔
      ProbeAt rowLe r e (flat closed b ls) (FieldChannels.wrap opt l o) := by
  cases opt
  · change ProbeAt rowLe r e (flat closed a ls) (.field l o) ↔ ProbeAt rowLe r e (flat closed b ls) (.field l o)
    rw [field,field]
    simp [mem]
  · change ProbeAt rowLe r e (flat closed a ls) (.optional l o) ↔ ProbeAt rowLe r e (flat closed b ls) (.optional l o)
    rw [optional,optional]
    simp [mem]

theorem other (a b : Nat → T) (ls : List Nat) (r : Nat) (e : E) (o : O)
    (off : ∀ opt l p, o ≠ FieldChannels.wrap opt l p) :
    ProbeAt rowLe r e (flat closed a ls) o ↔ ProbeAt rowLe r e (flat closed b ls) o := by
  cases o <;> try (cases ls <;> cases closed <;> cases r <;> rfl)
  case field l p => exact False.elim (off false l p rfl)
  case optional l p => exact False.elim (off true l p rfl)

private theorem classify (o : O) : (∃ opt l p, o = FieldChannels.wrap opt l p) ∨
    ∀ opt l p, o ≠ FieldChannels.wrap opt l p :=
  (Classical.em _).elim Or.inl (fun hn => Or.inr (fun opt l p h => hn ⟨opt,l,p,h⟩))

theorem target (Q : T) (p : Nat → T) (ls : List Nat) (r : Nat) :
    ProducerLeAt rowLe r Q (flat closed p ls) ↔
      ProducerLeAt rowLe r Q (flat closed (fun _ => .top) ls) ∧
      ∀ l ∈ ls, ∀ opt, ProducerLeAt rowLe r (FieldChannels.view l Q opt) (p l) := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have test (l : Nat) (m : l ∈ ls) (opt : Bool) :=
      (FieldChannels.view_exact l Q (p l) r opt).mp (fun e o a =>
        probe e _ ((present closed p ls l r e opt o m).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l m opt => (test l m opt).2⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · have pass := (present closed (fun _ => .top) ls l r e opt k m).mp seen
        have eq : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
        subst k
        exact (FieldChannels.view_exact l Q (p l) r opt).mpr (test l m opt) e .trivial
          (CommonFinite.probeAt_trivial _ _)
      · exact probe e _ ((absent closed _ _ ls l r e opt k m).mp seen)
    · exact probe e o ((other closed _ _ ls r e o off).mp seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (l : Nat) (m : l ∈ ls) (opt : Bool) : FieldChannels.parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((FieldChannels.view_probe l Q r e opt .trivial).mp
        (probe e _ ((present closed (fun _ => .top) ls l r e opt .trivial m).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (FieldChannels.view_exact l Q (p l) r opt).mpr ⟨gate l m opt,agree l m opt⟩ e k
          ((present closed p ls l r e opt k m).mp seen)
      · exact probe e _ ((absent closed _ _ ls l r e opt k m).mp seen)
    · exact probe e o ((other closed _ _ ls r e o off).mp seen)

theorem source (Q : T) (p : Nat → T) (ls : List Nat) (r : Nat) :
    ProducerLeAt rowLe r (flat closed p ls) Q ↔
      ProducerLeAt rowLe r (flat closed (fun _ => .bottom) ls) Q ∧
      ∀ l ∈ ls, ∀ opt, FieldChannels.demand l Q (p l) r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l m opt =>
      (FieldChannels.demand_exact l Q (p l) r opt).mp (fun e o seen =>
        (present closed p ls l r e opt o m).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (present closed _ ls l r e opt k m).mpr (CommonFinite.probeAt_bottom _ _)
      · exact (absent closed _ _ ls l r e opt k m).mp (probe e _ seen)
    · exact (other closed _ _ ls r e o off).mp (probe e o seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases m : l ∈ ls
      · exact (present closed _ ls l r e opt k m).mpr
          ((FieldChannels.demand_exact l Q (p l) r opt).mpr (agree l m opt) e k seen)
      · exact (absent closed _ _ ls l r e opt k m).mp (probe e _ seen)
    · exact (other closed _ _ ls r e o off).mp (probe e o seen)

def concrete (payload : Nat → Ty) : List Nat → Ty
  | [] => if closed then Common.exactEmpty else Common.emptyRecord
  | l :: ls => Common.record l (payload l) (concrete payload ls)

theorem observe_zero (payload : Nat → Ty) (ls : List Nat) :
    Common.observeTy 0 (concrete closed payload ls) = flat closed (fun _ => .bottom) ls := by
  induction ls with
  | nil => cases closed <;> rfl
  | cons l ls ih =>
    change CommonFinite.Ty.record l .bottom (Common.observeTy 0 (concrete closed payload ls)) = _
    exact congrArg (CommonFinite.Ty.record l .bottom) ih

theorem observe_succ (d : Nat) (payload : Nat → Ty) (ls : List Nat) :
    Common.observeTy (d+1) (concrete closed payload ls) = flat closed (fun l => Common.observeTy d (payload l)) ls := by
  induction ls with
  | nil => cases closed <;> rfl
  | cons l ls ih =>
    change CommonFinite.Ty.record l (Common.observeTy d (payload l)) (Common.observeTy (d+1) (concrete closed payload ls)) = _
    exact congrArg (CommonFinite.Ty.record l (Common.observeTy d (payload l))) ih

theorem concrete_mono (p q : Nat → Ty) (ls : List Nat)
    (all : ∀ l ∈ ls, Subtype (p l) (q l)) : Subtype (concrete closed p ls) (concrete closed q ls) := by
  induction ls with
  | nil => exact Common.subtype_refl _
  | cons l ls ih =>
    exact Common.common_record_mono l (all l List.mem_cons_self) (ih (fun k m => all k (List.mem_cons_of_mem _ m)))

end Yulang.I143.C683.WidthTable
