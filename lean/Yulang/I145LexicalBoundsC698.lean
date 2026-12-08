import Yulang.I145NameBoundsC698

namespace Yulang.I145.C698.Alloc

open Core.PresenceGeneration
open Yulang.I145.C697.Emitter
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots)

def WN (cut : Nat) (ls : List (Need n)) : Prop :=
  ∀ g ∈ ls, Within cut g.names
def WB (cut : Nat) (ls : List (Ty n)) : Prop :=
  ∀ g ∈ ls, WT cut g
def WF (cut : Nat) (f : Frame n) : Prop :=
  Below cut f.argName ∧ WB cut f.valBounds ∧ WC cut f.body
def WS (cut : Nat) (p : Step n) : Prop :=
  WC cut p.code ∧ WN cut p.needs ∧ ∀ r, p.frame = some r → WF cut r

theorem needs_mono {a b : Nat} {g : List (Need n)} (h : a ≤ b) (w : WN a g) : WN b g :=
  fun i mem => each_rel h (w i mem)

theorem bounds_mono {a b : Nat} {g : List (Ty n)} (h : a ≤ b) (w : WB a g) : WB b g :=
  fun i mem => each_rel h (w i mem)

theorem frame_mono {a b : Nat} {g : Frame n} (h : a ≤ b) (w : WF a g) : WF b g :=
  ⟨each_name h w.1,bounds_mono h w.2.1,code_mono h w.2.2⟩

theorem step_mono {a b : Nat} {g : Step n} (h : a ≤ b) (w : WS a g) : WS b g :=
  ⟨code_mono h w.1,needs_mono h w.2.1,fun f eq => frame_mono h (w.2.2 f eq)⟩

theorem no_frame {k : Nat} {c : Code n} {ls : List (Need n)} (hc : WC k c) (hn : WN k ls) :
    WS k ⟨c,ls,none⟩ := ⟨hc,hn,fun _ no => by cases no⟩

theorem needNil (k : Nat) : WN (n := n) k [] := by
  intro _ no; cases no

theorem needAppend {cut : Nat} {ls rs : List (Need n)} (wl : WN cut ls) (wr : WN cut rs) :
    WN cut (ls++rs) := fun g mem => (List.mem_append.mp mem).elim (wl g) (wr g)

theorem needOne {k : Nat} {g : Need n} (ok : Within k g.names) : WN k [g] :=
  fun _ mem => (List.mem_singleton.mp mem).symm ▸ ok

theorem needFilter {k : Nat} {q : Need n → Bool} {ls : List (Need n)} (w : WN k ls) :
    WN k (ls.filter q) := fun g h => w g (List.mem_filter.mp h).1

theorem valBounds {k : Nat} {a b : Ty n} (ha : WT k a) (hb : WT k b) :
    Within k (Need.val a b).names := (names_append _ _ _).mpr ⟨ha,hb⟩

theorem effBounds {k : Nat} {a b : Row n} (ha : WR k a) (hb : WR k b) :
    Within k (Need.eff a b).names := (names_append _ _ _).mpr ⟨ha,hb⟩

theorem valBounds_right {k : Nat} {a b : Ty n} (h : Within k (Need.val a b).names) : WT k b :=
  ((names_append _ _ _).mp h).2

theorem step_pure {k : Nat} {t : Ty n} (w : WT k t) : WS k (Step.pure t) :=
  no_frame (pureBounds w) (needNil k)

theorem step_purify {k : Nat} {x : Step n} (w : WS k x) : WS k x.purify :=
  ⟨pureBounds w.1.1,w.2⟩

theorem step_combine {k : Nat} {x y : Step n} (ctor : Ty n → Ty n → Ty n)
    (combine : ∀ {a b}, WT k a → WT k b → WT k (ctor a b)) (a : WS k x) (b : WS k y) :
    WS k (x.combine ctor y) :=
  no_frame ⟨combine a.1.1 b.1.1,joinBounds a.1.2 b.1.2⟩ (needAppend a.2.1 b.2.1)

theorem renTy {k l : Nat} (r : Name n → Name n) (f : ∀ i, Below k i → Below l (r i))
    (t : Ty n) (h : WT k t) : WT l (t.rename r) := by
  intro j held
  rw [ty_rename_names] at held
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp held
  exact eq ▸ f x (h x mem)

theorem renRow {k l : Nat} (r : Name n → Name n) (f : ∀ i, Below k i → Below l (r i))
    (t : Row n) (h : WR k t) : WR l (t.rename r) := by
  intro j held
  rw [row_rename_names] at held
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp held
  exact eq ▸ f x (h x mem)

theorem renCode {k l : Nat} (r : Name n → Name n) (f : ∀ i, Below k i → Below l (r i))
    (t : Code n) (h : WC k t) : WC l (t.rename r) :=
  ⟨renTy r f _ h.1,renRow r f _ h.2⟩

theorem renNeed {k l : Nat} (r : Name n → Name n) (f : ∀ i, Below k i → Below l (r i))
    (g : Need n) (h : Within k g.names) : Within l (g.rename r).names := by
  cases g with
  | val a b =>
    have before := (names_append _ (typeSlots a) (typeSlots b)).mp h
    exact valBounds (renTy r f a before.1) (renTy r f b before.2)
  | eff a b =>
    have before := (names_append _ (rowSlots a) (rowSlots b)).mp h
    exact effBounds (renRow r f a before.1) (renRow r f b before.2)

theorem renStep {k l : Nat} (r : Name n → Name n) (f : ∀ i, Below k i → Below l (r i))
    (p : Step n) (h : WS k p) : WS l (p.rename r) := by
  refine ⟨renCode r f p.code h.1,?_ ,?_⟩
  · intro g mem
    obtain ⟨old,oldMem,rfl⟩ := List.mem_map.mp mem
    exact renNeed r f old (h.2.1 old oldMem)
  · intro out both
    have renamed : p.frame.map (Frame.rename r) = some out := both
    obtain ⟨old,found,e⟩ := Option.map_eq_some_iff.mp renamed
    obtain rfl := e
    have q := h.2.2 old found
    refine ⟨f _ q.1,?_ ,renCode r f _ q.2.2⟩
    intro b mem
    obtain ⟨t,inside,rfl⟩ := List.mem_map.mp mem
    exact renTy r f t (q.2.1 t inside)

def ReadySaved (k : Nat) (slot : Saved n) : Prop :=
  match slot with
  | .mono c => WC k c
  | .poly c lo hi => lo ≤ hi ∧ hi ≤ k ∧ WS hi c

abbrev SafeEnv (k : Nat) (env : List (Saved n)) := ∀ p ∈ env, ReadySaved k p

theorem saved_mono {a b : Nat} {s : Saved n} (le : a ≤ b) (h : ReadySaved a s) : ReadySaved b s := by
  cases s with
  | mono c => exact code_mono le h
  | poly p l u => exact ⟨h.1,Nat.le_trans h.2.1 le,h.2.2⟩

theorem env_mono {a b : Nat} {env : List (Saved n)} (le : a ≤ b) (h : SafeEnv a env) :
    SafeEnv b env := fun x mem => saved_mono le (h x mem)

theorem consEnv {k : Nat} {env : List (Saved n)} {p : Saved n} (s : ReadySaved k p)
    (old : SafeEnv k env) : SafeEnv k (p::env) := by
  intro slot mem
  rcases List.mem_cons.mp mem with rfl | tails
  · exact s
  · exact old _ tails

theorem move_keeps_range (lo hi cut : Nat) (oldInside : hi ≤ cut)
    (x : Name n) (h : Below hi x) : Below (cut+(hi-lo)) (move lo hi cut x) := by
  cases x with
  | operation _ => trivial
  | parameter k =>
    cases k with
    | center _ => trivial
    | localSlot j =>
      change j < hi at h
      simp only [move]
      split
      · rename_i check
        have q : lo ≤ j := by simpa [h] using check
        change cut+(j-lo) < cut+(hi-lo)
        omega
      · change j < cut+(hi-lo)
        omega

theorem use_consistent (k : Nat) (slot : Saved n) (safe : ReadySaved k slot) :
    k ≤ (use slot k).2 ∧ WS (use slot k).2 (use slot k).1 := by
  cases slot with
  | mono c => exact ⟨Nat.le_refl _,no_frame safe (needNil k)⟩
  | poly c lo hi =>
    exact ⟨by simp [use],step_purify
      (renStep (move lo hi k) (move_keeps_range _ _ _ safe.2.1) c safe.2.2)⟩

end Yulang.I145.C698.Alloc
