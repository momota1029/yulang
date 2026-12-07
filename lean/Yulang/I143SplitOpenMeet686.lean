import Yulang.I143OpenMeetBarrier686

/-! The exact meet layout needs two payload tables. Its required read
contributes only where required; its optional read collects both
constraints. We do not install it in the tied parser. -/
namespace Yulang.I143.C686.SplitOpenMeet
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (flat profile)
open C684.SplitChannels (mask_inter)
open C684.OptionalOnly (mask_union)

def surface (required optional : Nat → T) (m c : List Nat) : T :=
  .inter (flat false required m) (.union (flat false optional c) .exactEmpty)

def concrete (required optional : Nat → Ty) (m c : List Nat) : Ty :=
  .inter (C683.WidthTable.concrete false required m)
    (.union (C683.WidthTable.concrete false optional c) Common.exactEmpty)

theorem field_read (p q : Nat → T) (m c : List Nat) (l r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (surface p q m c) (.field l o) ↔
      (l ∈ m ∧ l ∉ h) ∧ ProbeAt rowLe r e (p l) o := by
  unfold surface
  rw [mask_inter,mask_union,C683.WidthTable.field_mask,C683.WidthTable.field_mask]
  have no : ¬ MaskedProbeAt rowLe r e h .exactEmpty (.field l o) := by
    cases r <;> simp [MaskedProbeAt,MaskedProbeStep]
  simp [no]

theorem optional_read (p q : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c)
    (l r : Nat) (e : E) (h : List Nat) (o : O)
    (preserves : l ∈ m → ProbeAt rowLe r e (p l) o → ProbeAt rowLe r e (q l) o) :
    MaskedProbeAt rowLe r e h (surface p q m c) (.optional l o) ↔
      profile false c l h (ProbeAt rowLe r e (q l) o) o := by
  unfold surface
  rw [mask_inter,mask_union,C683.WidthTable.optional_mask,C683.WidthTable.optional_mask]
  have ex : MaskedProbeAt rowLe r e h .exactEmpty (.optional l o) ↔
      l ∉ h ∨ o = .trivial := by
    cases r <;> simp [MaskedProbeAt,MaskedProbeStep]
  rw [ex]
  by_cases mc : l ∈ c <;> by_cases mm : l ∈ m <;> by_cases mh : l ∈ h <;>
    simp [profile,mc,mm,mh] <;> grind

private theorem shape_same (p q : Nat → T) (m c : List Nat) (r : Nat) (e : E) (h : List Nat) (o : O)
    (off : OpenJoin.structuralTag o) :
    MaskedProbeAt rowLe r e h (surface p q m c) o ↔ OpenJoin.seesRecord e o := by
  have refl := OpenJoin.surface_shape p m c r e h o off
  have eq : MaskedProbeAt rowLe r e h (surface p q m c) o ↔
      MaskedProbeAt rowLe r e h (C684.OpenOnly.surface p m c) o := by
    cases r <;> cases o <;> cases m <;> cases c <;>
      simp_all [surface,C684.OpenOnly.surface,C683.WidthTable.flat,OpenJoin.structuralTag,MaskedProbeAt,MaskedProbeStep]
  exact eq.trans refl

def blend (combine : α → α → α) (a b : List Nat) (p q : Nat → α) (l : Nat) : α :=
  if l ∈ a then if l ∈ b then combine (p l) (q l) else p l else q l

theorem probe_blend (a b : List Nat) (p q : Nat → T) (l r : Nat) (e : E) (o : O) (hit : l ∈ a ++ b) :
    ProbeAt rowLe r e (blend (.inter · ·) a b p q l) o ↔
      (l ∈ a ∧ ProbeAt rowLe r e (p l) o) ∨ (l ∈ b ∧ ProbeAt rowLe r e (q l) o) := by
  by_cases ha : l ∈ a <;> by_cases hb : l ∈ b <;>
    simp_all [blend,CommonFinite.probeAt_inter]

theorem read_dominance (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → T) (l r : Nat) (e : E) (o : O) (lHit : l ∈ a ++ b)
    (sees : ProbeAt rowLe r e (blend (.inter · ·) a b p q l) o) :
    ProbeAt rowLe r e (blend (.inter · ·) c d p q l) o := by
  have larger : l ∈ c ++ d := (List.mem_append.mp lHit).elim
    (fun h => List.mem_append_left _ (sa l h)) (fun h => List.mem_append_right _ (sb l h))
  apply (probe_blend c d p q l r e o larger).mpr
  rcases (probe_blend a b p q l r e o lHit).mp sees with left | right
  · exact Or.inl ⟨sa l left.1,left.2⟩
  · exact Or.inr ⟨sb l right.1,right.2⟩

theorem mask_exact (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → T) (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.inter (C684.OpenOnly.surface p a c) (C684.OpenOnly.surface q b d)) o ↔
      MaskedProbeAt rowLe r e h
        (surface (blend (.inter · ·) a b p q) (blend (.inter · ·) c d p q) (a++b) (c++d)) o := by
  have sub : ∀ l ∈ a ++ b, l ∈ c ++ d := fun l yes => (List.mem_append.mp yes).elim
    (fun m => List.mem_append_left _ (sa l m)) (fun m => List.mem_append_right _ (sb l m))
  cases o
  case field l o =>
    rw [mask_inter,C684.OpenOnly.field_mask,C684.OpenOnly.field_mask,field_read]
    by_cases hit : l ∈ a ++ b
    · rw [probe_blend _ _ _ _ _ _ _ _ hit]
      simp only [hit,true_and]
      grind
    · have ha : l ∉ a := fun h => hit (List.mem_append_left _ h)
      have hb : l ∉ b := fun h => hit (List.mem_append_right _ h)
      simp [hit,ha,hb]
  case optional l o =>
    rw [mask_inter,C684.OpenOnly.optional_mask _ _ _ sa,C684.OpenOnly.optional_mask _ _ _ sb,
      optional_read _ _ _ _ sub _ _ _ _ _ (read_dominance a b c d sa sb p q l r e o)]
    by_cases hit : l ∈ c ++ d
    · rw [probe_blend _ _ _ _ _ _ _ _ hit]
      simp [profile,hit]
      grind
    · have hc : l ∉ c := fun h => hit (List.mem_append_left _ h)
      have hd : l ∉ d := fun h => hit (List.mem_append_right _ h)
      simp [profile,hit,hc,hd]
  all_goals
    rw [mask_inter,OpenJoin.surface_shape _ _ _ _ _ _ _ (by trivial),
      OpenJoin.surface_shape _ _ _ _ _ _ _ (by trivial),shape_same _ _ _ _ _ _ _ _ (by trivial)]
    simp

theorem observe_zero (p q : Nat → Ty) (m c : List Nat) :
    Common.observeTy 0 (concrete p q m c) = surface (fun _ => .bottom) (fun _ => .bottom) m c := by
  unfold concrete surface
  change CommonFinite.Ty.inter (Common.observeTy 0 (C683.WidthTable.concrete false p m))
    (.union (Common.observeTy 0 (C683.WidthTable.concrete false q c)) .exactEmpty) = _
  rw [C683.WidthTable.observe_zero,C683.WidthTable.observe_zero]

theorem observe_succ (depth : Nat) (p q : Nat → Ty) (m c : List Nat) :
    Common.observeTy (depth+1) (concrete p q m c) =
      surface (fun l => Common.observeTy depth (p l)) (fun l => Common.observeTy depth (q l)) m c := by
  unfold concrete surface
  change CommonFinite.Ty.inter (Common.observeTy (depth+1) (C683.WidthTable.concrete false p m))
    (.union (Common.observeTy (depth+1) (C683.WidthTable.concrete false q c)) .exactEmpty) = _
  rw [C683.WidthTable.observe_succ,C683.WidthTable.observe_succ]

theorem probeCongr (p q p' q' : Nat → T) (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c)
    (r : Nat) (e : E) (h : List Nat) (o : O)
    (preserves : ∀ l ∈ m, ∀ t, ProbeAt rowLe r e (p l) t → ProbeAt rowLe r e (q l) t)
    (rp : ∀ l t, ProbeAt rowLe r e (p l) t ↔ ProbeAt rowLe r e (p' l) t)
    (rq : ∀ l t, ProbeAt rowLe r e (q l) t ↔ ProbeAt rowLe r e (q' l) t) :
    MaskedProbeAt rowLe r e h (surface p q m c) o ↔ MaskedProbeAt rowLe r e h (surface p' q' m c) o := by
  cases o
  case field l o => rw [field_read,field_read,rp]
  case optional l o =>
    have same : l ∈ m → ProbeAt rowLe r e (p' l) o → ProbeAt rowLe r e (q' l) o :=
      fun lm h => (rq l o).mp (preserves l lm o ((rp l o).mpr h))
    rw [optional_read _ _ _ _ sub _ _ _ _ _ (fun lm => preserves l lm o),
         optional_read _ _ _ _ sub _ _ _ _ _ same,rq]
  all_goals
    rw [shape_same _ _ _ _ _ _ _ _ (by trivial),shape_same _ _ _ _ _ _ _ _ (by trivial)]

theorem concrete_exact (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → Ty) :
    Common.Equivalent (.inter (C684.OpenOnly.concrete p a c) (C684.OpenOnly.concrete q b d))
      (concrete (blend (.inter · ·) a b p q) (blend (.inter · ·) c d p q) (a++b) (c++d)) := by
  have all (depth r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy depth (.inter (C684.OpenOnly.concrete p a c)
        (C684.OpenOnly.concrete q b d))) o ↔
      ProbeAt rowLe r e (Common.observeTy depth
        (concrete (blend (.inter · ·) a b p q) (blend (.inter · ·) c d p q) (a++b) (c++d))) o := by
    cases depth with
    | zero =>
      change ProbeAt rowLe r e (.inter (Common.observeTy 0 (C684.OpenOnly.concrete p a c))
        (Common.observeTy 0 (C684.OpenOnly.concrete q b d))) o ↔ _
      rw [C684.OpenOnly.observe_zero,C684.OpenOnly.observe_zero,observe_zero]
      have h := mask_exact a b c d sa sb (fun _ => .bottom) (fun _ => .bottom) r e [] o
      have sub : ∀ l ∈ a ++ b, l ∈ c ++ d := fun l yes => (List.mem_append.mp yes).elim
        (fun m => List.mem_append_left _ (sa l m)) (fun m => List.mem_append_right _ (sb l m))
      have aux (one two : List Nat) (l : Nat) (t : O) :
          ProbeAt rowLe r e (blend (.inter · ·) one two (fun _ => .bottom) (fun _ => .bottom) l) t ↔
            ProbeAt rowLe r e (.bottom : T) t := by
        by_cases m : l ∈ one <;> by_cases n : l ∈ two <;> simp [blend,m,n,CommonFinite.probeAt_inter]
      have congruent := probeCongr _ _ (fun _ => .bottom) (fun _ => .bottom) (a++b) (c++d)
        sub r e [] o (fun l lm t => read_dominance a b c d sa sb _ _ l r e t lm)
        (aux a b) (aux c d)
      cases r <;> exact h.trans congruent
    | succ depth =>
      change ProbeAt rowLe r e (.inter (Common.observeTy (depth+1) (C684.OpenOnly.concrete p a c))
        (Common.observeTy (depth+1) (C684.OpenOnly.concrete q b d))) o ↔ _
      rw [C684.OpenOnly.observe_succ,C684.OpenOnly.observe_succ,observe_succ]
      have comm (l1 l2 : List Nat) :
          (fun l => Common.observeTy depth (blend (.inter · ·) l1 l2 p q l)) =
            blend (.inter · ·) l1 l2 (fun l => Common.observeTy depth (p l))
              (fun l => Common.observeTy depth (q l)) := by
        funext l
        by_cases h1 : l ∈ l1 <;> by_cases h2 : l ∈ l2 <;> simp [blend,h1,h2]
        cases depth <;> rfl
      rw [comm,comm]
      have h := mask_exact a b c d sa sb (fun l => Common.observeTy depth (p l))
        (fun l => Common.observeTy depth (q l)) r e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C686.SplitOpenMeet
