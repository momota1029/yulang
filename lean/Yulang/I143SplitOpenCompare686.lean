import Yulang.I143SplitDefault686

namespace Yulang.I143.C686.SplitOpenCompare
open Common (rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C682
open C682.FieldChannels (wrap)
open C684.SplitChannels (Tracks)
open C683.WidthTable (profile)
open SplitOpenMeet (surface field_read optional_read)

def payload (p q : Nat → T) (opt : Bool) (l : Nat) : T := if opt then q l else p l

def Dominates (r : Nat) (m : List Nat) (p q : Nat → T) : Prop :=
  ∀ l ∈ m, ∀ e o, ProbeAt rowLe r e (p l) o → ProbeAt rowLe r e (q l) o

theorem const_dom (r : Nat) (m : List Nat) (t : T) : Dominates r m (fun _ => t) (fun _ => t) :=
  fun _ _ _ _ h => h

theorem channel (p q : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c) (dom : Dominates r m p q)
    (l : Nat) (e : E) (opt : Bool) (o : O) (act : Tracks m c opt l) :
    ProbeAt rowLe r e (surface p q m c) (wrap opt l o) ↔ ProbeAt rowLe r e (payload p q opt l) o := by
  cases opt with
  | false =>
    have mem : l ∈ m := act
    have k := field_read p q m c l r e [] o
    simp only [mem,List.not_mem_nil,not_false_eq_true,and_true,true_and] at k
    cases r <;> exact k
  | true =>
    have mem : l ∈ c := act
    have k := optional_read p q m c sub l r e [] o (fun yes => dom l yes e o)
    simp [profile,mem] at k
    have k' := k.trans ⟨fun h => h.elim id (fun e => e ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
    cases r <;> exact k'

theorem off_channel (p q p' q' : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c)
    (dom : Dominates r m p q) (dom' : Dominates r m p' q')
    (l : Nat) (e : E) (opt : Bool) (o : O) (act : ¬ Tracks m c opt l) :
    ProbeAt rowLe r e (surface p q m c) (wrap opt l o) ↔
      ProbeAt rowLe r e (surface p' q' m c) (wrap opt l o) := by
  cases opt with
  | false =>
    have mem : l ∉ m := act
    have a := field_read p q m c l r e [] o
    have b := field_read p' q' m c l r e [] o
    simp [mem] at a b
    cases r <;> exact ⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩
  | true =>
    have mem : l ∉ c := act
    have a := optional_read p q m c sub l r e [] o (fun yes => dom l yes e o)
    have b := optional_read p' q' m c sub l r e [] o (fun yes => dom' l yes e o)
    simp [profile,mem] at a b
    cases r <;> exact a.trans b.symm

private theorem shape_same (p q : Nat → T) (m c : List Nat) (r : Nat) (e : E) (h : List Nat) (o : O)
    (off : OpenJoin.structuralTag o) :
    MaskedProbeAt rowLe r e h (surface p q m c) o ↔ OpenJoin.seesRecord e o := by
  have refl := OpenJoin.surface_shape p m c r e h o off
  have eq : MaskedProbeAt rowLe r e h (surface p q m c) o ↔
      MaskedProbeAt rowLe r e h (C684.OpenOnly.surface p m c) o := by
    cases r <;> cases o <;> cases m <;> cases c <;>
      simp_all [surface,C684.OpenOnly.surface,C683.WidthTable.flat,OpenJoin.structuralTag,MaskedProbeAt,MaskedProbeStep]
  exact eq.trans refl

theorem other (p q p' q' : Nat → T) (m c : List Nat) (r : Nat) (e : E) (o : O)
    (off : ∀ opt l sub, o ≠ wrap opt l sub) :
    ProbeAt rowLe r e (surface p q m c) o ↔ ProbeAt rowLe r e (surface p' q' m c) o := by
  have structural : OpenJoin.structuralTag o := by
    cases o with
    | field l s => exact False.elim (off false l s rfl)
    | optional l s => exact False.elim (off true l s rfl)
    | _ => all_goals trivial
  have k := (shape_same p q m c r e [] o structural).trans (shape_same p' q' m c r e [] o structural).symm
  cases r <;> exact k

private theorem classify (o : O) : (∃ opt l p, o = FieldChannels.wrap opt l p) ∨
    ∀ opt l p, o ≠ FieldChannels.wrap opt l p :=
  (Classical.em _).elim Or.inl (fun hn => Or.inr (fun opt l p h => hn ⟨opt,l,p,h⟩))

theorem target (Q : T) (p q : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c)
    (r : Nat) (dom : Dominates r m p q) :
    ProducerLeAt rowLe r Q (surface p q m c) ↔
      ProducerLeAt rowLe r Q (surface (fun _ => .top) (fun _ => .top) m c) ∧
      ∀ l opt, Tracks m c opt l → ProducerLeAt rowLe r (FieldChannels.view l Q opt) (payload p q opt l) := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have test (l : Nat) (opt : Bool) (seen : Tracks m c opt l) :=
      (FieldChannels.view_exact l Q (payload p q opt l) r opt).mp (fun e o a =>
        probe e _ ((channel p q m c sub dom l e opt o seen).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l opt h => (test l opt h).2⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · have pass := (channel (fun _ => .top) (fun _ => .top) m c sub (const_dom r m _) l e opt k on).mp seen
        simp only [payload,ite_self] at pass
        have eq : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
        subst k
        exact (FieldChannels.view_exact l Q (payload p q opt l) r opt).mpr (test l opt on) e .trivial
          (CommonFinite.probeAt_trivial _ _)
      · exact probe e _ ((off_channel _ _ _ _ m c sub (const_dom r m _) dom l e opt k on).mp seen)
    · exact probe e o ((other _ _ _ _ m c r e o off).mp seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (l : Nat) (opt : Bool) (seen : Tracks m c opt l) : FieldChannels.parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((FieldChannels.view_probe l Q r e opt .trivial).mp
        (probe e _ ((channel (fun _ => .top) (fun _ => .top) m c sub (const_dom r m _) l e opt .trivial seen).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (FieldChannels.view_exact l Q (payload p q opt l) r opt).mpr ⟨gate l opt on,agree l opt on⟩ e k
          ((channel p q m c sub dom l e opt k on).mp seen)
      · exact probe e _ ((off_channel _ _ _ _ m c sub dom (const_dom r m _) l e opt k on).mp seen)
    · exact probe e o ((other _ _ _ _ m c r e o off).mp seen)

theorem source (Q : T) (p q : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c)
    (r : Nat) (dom : Dominates r m p q) :
    ProducerLeAt rowLe r (surface p q m c) Q ↔
      ProducerLeAt rowLe r (surface (fun _ => .bottom) (fun _ => .bottom) m c) Q ∧
      ∀ l opt, Tracks m c opt l → FieldChannels.demand l Q (payload p q opt l) r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l opt on =>
      (FieldChannels.demand_exact l Q (payload p q opt l) r opt).mp (fun e o seen =>
        (channel p q m c sub dom l e opt o on).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (channel _ _ m c sub (const_dom r m .bottom) l e opt k on).mpr (by simpa only [payload,ite_self] using (CommonFinite.probeAt_bottom r k))
      · exact (off_channel _ _ _ _ m c sub dom (const_dom r m _) l e opt k on).mp (probe e _ seen)
    · exact (other _ _ _ _ m c r e o off).mp (probe e o seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (channel _ _ m c sub dom l e opt k on).mpr
          ((FieldChannels.demand_exact l Q (payload p q opt l) r opt).mpr (agree l opt on) e k seen)
      · exact (off_channel _ _ _ _ m c sub (const_dom r m _) dom l e opt k on).mp (probe e _ seen)
    · exact (other _ _ _ _ m c r e o off).mp (probe e o seen)


end Yulang.I143.C686.SplitOpenCompare
