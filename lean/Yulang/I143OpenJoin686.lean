import Yulang.I143InfiniteFibre686
import Yulang.I143RecursiveRecord686

/-! Union of two tied open profiles keeps only labels shared by their
corresponding channels. Shared payloads are combined by the actual union. -/
namespace Yulang.I143.C686.OpenJoin
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open C684.OpenOnly (concrete surface field_mask optional_mask observe_succ observe_zero)

def common (a b : List Nat) : List Nat := a.filter b.contains

theorem common_exact (a b : List Nat) (l : Nat) : l ∈ common a b ↔ l ∈ a ∧ l ∈ b := by
  simp [common]

theorem common_sub (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d) :
    ∀ l ∈ common a b, l ∈ common c d := by
  intro l both
  obtain ⟨aHit,bHit⟩ := (common_exact a b l).mp both
  exact (common_exact c d l).mpr ⟨sa l aHit,sb l bHit⟩

def structuralTag : O → Prop
  | .field _ _ | .optional _ _ => False
  | _ => True

def seesRecord (e : E) : O → Prop
  | .trivial | .records => True
  | .role k => .records ∈ e.roles k
  | _ => False

private theorem flat_shape (p : Nat → T) (ls : List Nat) (r : Nat) (e : E) (h : List Nat)
    (o : O) (kind : structuralTag o) :
    MaskedProbeAt rowLe r e h (C683.WidthTable.flat false p ls) o ↔ seesRecord e o := by
  cases ls <;> cases r <;> cases o <;>
    simp_all [structuralTag,seesRecord,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

private theorem ex_shape (r : Nat) (e : E) (h : List Nat) (o : O) (kind : structuralTag o) :
    MaskedProbeAt rowLe r e h (.exactEmpty : T) o ↔ seesRecord e o := by
  cases r <;> cases o <;> simp_all [structuralTag,seesRecord,MaskedProbeAt,MaskedProbeStep]

theorem surface_shape (p : Nat → T) (a b : List Nat) (r : Nat) (e : E) (h : List Nat)
    (o : O) (kind : structuralTag o) :
    MaskedProbeAt rowLe r e h (surface p a b) o ↔ seesRecord e o := by
  unfold surface
  rw [C684.SplitChannels.mask_inter,C684.OptionalOnly.mask_union,
    flat_shape p a r e h o kind,flat_shape p b r e h o kind,ex_shape r e h o kind]
  simp

theorem profile_payload (p q : Nat → T) (a c : List Nat) (sub : ∀ l ∈ a, l ∈ c)
    (r : Nat) (e : E) (h : List Nat) (o : O) 
    (same : ∀ l ∈ c, ∀ t, ProbeAt rowLe r e (p l) t ↔ ProbeAt rowLe r e (q l) t) :
    MaskedProbeAt rowLe r e h (surface p a c) o ↔ MaskedProbeAt rowLe r e h (surface q a c) o := by
  cases o
  case field l o =>
    rw [field_mask,field_mask]
    exact and_congr_right (fun seen => same l (sub l seen.1) o)
  case optional l o =>
    rw [optional_mask _ _ _ sub,optional_mask _ _ _ sub]
    by_cases yes : l ∈ c
    · rw [same l yes o]
    · simp [profile,yes]
  all_goals rw [surface_shape _ _ _ _ _ _ _ (by trivial),surface_shape _ _ _ _ _ _ _ (by trivial)]

theorem mask_exact (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → T) (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.union (surface p a c) (surface q b d)) o ↔
      MaskedProbeAt rowLe r e h
        (surface (fun l => .union (p l) (q l)) (common a b) (common c d)) o := by
  cases o
  case field l o =>
    rw [C684.OptionalOnly.mask_union,field_mask,field_mask,field_mask,common_exact]
    rw [CommonFinite.probeAt_union]
    exact ⟨fun ⟨⟨⟨ap,free⟩,pp⟩,⟨⟨bp,_⟩,qp⟩⟩ => ⟨⟨⟨ap,bp⟩,free⟩,pp,qp⟩,
      fun ⟨⟨⟨ap,bp⟩,free⟩,pp,qp⟩ => ⟨⟨⟨ap,free⟩,pp⟩,⟨⟨bp,free⟩,qp⟩⟩⟩
  case optional l o =>
    rw [C684.OptionalOnly.mask_union,optional_mask _ _ _ sa,optional_mask _ _ _ sb,
      optional_mask _ _ _ (common_sub a b c d sa sb),CommonFinite.probeAt_union]
    by_cases left : l ∈ c <;> by_cases right : l ∈ d <;> by_cases held : l ∈ h <;>
      simp [profile,common_exact,left,right,held] <;> grind
  all_goals
    rw [C684.OptionalOnly.mask_union,surface_shape _ _ _ _ _ _ _ (by trivial),
      surface_shape _ _ _ _ _ _ _ (by trivial),surface_shape _ _ _ _ _ _ _ (by trivial)]
    simp

theorem concrete_exact (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → Ty) :
    Common.Equivalent (.union (concrete p a c) (concrete q b d))
      (concrete (fun l => .union (p l) (q l)) (common a b) (common c d)) := by
  have test (depth r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy depth (.union (concrete p a c) (concrete q b d))) o ↔
      ProbeAt rowLe r e
        (Common.observeTy depth (concrete (fun l => .union (p l) (q l)) (common a b) (common c d))) o := by
    cases depth with
    | zero =>
      change ProbeAt rowLe r e (.union (Common.observeTy 0 (concrete p a c))
        (Common.observeTy 0 (concrete q b d))) o ↔ _
      rw [observe_zero,observe_zero,observe_zero]
      have h := mask_exact a b c d sa sb (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have same := profile_payload (fun _ => .union .bottom .bottom) (fun _ => .bottom)
        (common a b) (common c d) (common_sub a b c d sa sb) r e [] o
        (fun _ _ t => by rw [CommonFinite.probeAt_union]; simp)
      cases r <;> exact h.trans same
    | succ depth =>
      change ProbeAt rowLe r e (.union (Common.observeTy (depth+1) (concrete p a c))
        (Common.observeTy (depth+1) (concrete q b d))) o ↔ _
      rw [observe_succ,observe_succ,observe_succ]
      exact (by
        have h := mask_exact a b c d sa sb
          (fun l => Common.observeTy depth (p l)) (fun l => Common.observeTy depth (q l)) r e [] o
        cases r <;> exact h)
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (test d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (test d r e o).mp h)⟩

end Yulang.I143.C686.OpenJoin
