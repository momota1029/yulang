import Yulang.I143RankPackets681

/-! A variant permutation acts on all observer data with variant heads,
without moving record fields, effect labels, or role names. This applies
to *finite* approximants and the actual contextual probe at any rank. -/
namespace Yulang.I143.C681.TagEquivariance

open Rectangles (T)
open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open ProducerContextual (Head)

abbrev Obs := CommonFinite.Observation Row
abbrev Env := CommonFinite.Environment Row

def head (f : Nat → Nat) : Head → Head
  | .variant i => .variant (f i)
  | h => h

def ty (f : Nat → Nat) : T → T
  | .union a b => .union (ty f a) (ty f b)
  | .inter a b => .inter (ty f a) (ty f b)
  | .pair a b => .pair (ty f a) (ty f b)
  | .record i a b => .record i (ty f a) (ty f b)
  | .recordDefault i a b => .recordDefault i (ty f a) (ty f b)
  | .variant i a => .variant (f i) (ty f a)
  | .arrow a ri b ro => .arrow (ty f a) ri (ty f b) ro
  | .mask is a => .mask is (ty f a)
  | t => t

def observation (f : Nat → Nat) : Obs → Obs
  | .pairFirst o => .pairFirst (observation f o)
  | .pairLast o => .pairLast (observation f o)
  | .field i o => .field i (observation f o)
  | .optional i o => .optional i (observation f o)
  | .variant i o => .variant (f i) (observation f o)
  | .arrowResult o => .arrowResult (observation f o)
  | o => o

def environment (f : Nat → Nat) (e : Env) : Env :=
  ⟨fun i => ty f (e.types i),fun i => (e.roles i).map (head f)⟩

variable (f : Nat → Nat) (inv : ∀ i, f (f i) = i)
include inv

theorem head_twice (h : Head) : head f (head f h) = h := by
  cases h <;> simp [head,inv]

theorem ty_twice (t : T) : ty f (ty f t) = t := by
  induction t <;> simp [ty, *]

theorem observation_twice (o : Obs) : observation f (observation f o) = o := by
  induction o <;> simp [observation, *]

theorem environment_twice (e : Env) : environment f (environment f e) = e := by
  cases e with
  | mk types roles =>
    have val : (fun i => ty f (ty f (types i))) = types := funext fun i => ty_twice f inv _
    have r : (fun i => ((roles i).map (head f)).map (head f)) = roles := by
      funext i
      simp [List.map_map,Function.comp_def,head_twice f inv]
    change CommonFinite.Environment.mk (fun i => ty f (ty f (types i)))
      (fun i => ((roles i).map (head f)).map (head f)) = _
    rw [val,r]

private theorem equal_iff (i j : Nat) : f i = f j ↔ i = j :=
  ⟨fun eq => by simpa only [inv] using congrArg f eq,congrArg f⟩

private theorem heads_member (ls : List Head) (h : Head) :
    head f h ∈ ls.map (head f) ↔ h ∈ ls := by
  constructor
  · intro yes
    obtain ⟨a,member,eq⟩ := List.mem_map.mp yes
    have same := congrArg (head f) eq
    rw [head_twice f inv,head_twice f inv] at same
    simpa [same] using member
  · intro hmem
    exact List.mem_map.mpr ⟨_,hmem,rfl⟩

private theorem variant_role (ls : List Head) (i : Nat) :
    Head.variant (f i) ∈ ls.map (head f) ↔ Head.variant i ∈ ls :=
  heads_member f inv ls (.variant i)

private theorem fixed_roles (ls : List Head) (h : Head) (fixed : head f h = h) :
    h ∈ ls.map (head f) ↔ h ∈ ls := by
  simpa only [fixed] using heads_member f inv ls h

omit inv in
private theorem isTrivial (o : Obs) : observation f o = .trivial ↔ o = .trivial := by
  cases o <;> simp [observation]

omit inv in
private theorem unionStep (e : Env) (p : T → T → Prop) (m : List Nat) (a b : T) (o : Obs)
    (nontrivial : o ≠ .trivial) :
    MaskedProbeStep rowLe e p m (.union a b) o ↔
      MaskedProbeStep rowLe e p m a o ∧ MaskedProbeStep rowLe e p m b o := by
  cases o <;> first | rfl | contradiction

omit inv in
private theorem interStep (e : Env) (p : T → T → Prop) (m : List Nat) (a b : T) (o : Obs)
    (nontrivial : o ≠ .trivial) :
    MaskedProbeStep rowLe e p m (.inter a b) o ↔
      MaskedProbeStep rowLe e p m a o ∨ MaskedProbeStep rowLe e p m b o := by
  cases o <;> first | rfl | contradiction

omit inv in
private theorem maskStep (e : Env) (p : T → T → Prop) (m k : List Nat) (a : T) (o : Obs)
    (nontrivial : o ≠ .trivial) :
    MaskedProbeStep rowLe e p m (.mask k a) o ↔ MaskedProbeStep rowLe e p (m++k) a o := by
  cases o <;> first | rfl | contradiction

theorem step (e : Env) (p p' : T → T → Prop)
    (order : ∀ a b, p' (ty f a) (ty f b) ↔ p a b)
    (m : List Nat) (t : T) (o : Obs) :
    MaskedProbeStep rowLe (environment f e) p' m (ty f t) (observation f o) ↔
      MaskedProbeStep rowLe e p m t o := by
  induction t generalizing m o
  case base b =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) (.base b) rfl
  case bottom => cases o <;> rfl
  case top => cases o <;> rfl
  case union a b ia ib =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have renamed : observation f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (unionStep _ _ _ _ _ _ renamed).trans
        ((and_congr (ia m o) (ib m o)).trans (unionStep _ _ _ _ _ _ h).symm)
  case inter a b ia ib =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have renamed : observation f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (interStep _ _ _ _ _ _ renamed).trans
        ((or_congr (ia m o) (ib m o)).trans (interStep _ _ _ _ _ _ h).symm)
  case pair a b ia ib =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .pair rfl
    case pairFirst child => exact ia [] child
    case pairLast child => exact ib [] child
  case emptyRecord =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .records rfl
    case optional label child => exact isTrivial f child
  case exactEmpty =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .records rfl
    case optional label child => exact or_congr Iff.rfl (isTrivial f child)
  case record key a b ia ib =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .records rfl
    case field label child =>
      simp only [ty,observation,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,observation] using (ia [] child)
      · simpa only [h,ite_false,observation] using (ib m (.field label child))
    case optional label child =>
      simp only [ty,observation,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,observation] using (ia [] child)
      · simpa only [h,ite_false,observation] using (or_congr (ib m (.optional label child)) (isTrivial f child))
  case recordDefault key a b ia ib =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .records rfl
    case field label child =>
      simp only [ty,observation,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,observation] using
          (and_congr (ia m (.optional label child)) (or_congr (ia m (.field label .trivial)) (ib [] child)))
      · simpa only [h,ite_false,observation] using (ia m (.field label child))
    case optional label child =>
      simp only [ty,observation,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,observation] using (or_congr
          (and_congr (ia m (.optional label child)) (or_congr (ia m (.field label .trivial)) (ib [] child)))
          (isTrivial f child))
      · simpa only [h,ite_false,observation] using (or_congr (ia m (.optional label child)) (isTrivial f child))
  case variant key a ia =>
    cases o <;> try rfl
    case role name => exact variant_role f inv (e.roles name) key
    case variant label child => exact and_congr (equal_iff f inv key label) (ia [] child)
  case arrow a ri b ro ia ib =>
    cases o <;> try rfl
    case role name => exact fixed_roles f inv (e.roles name) .arrow rfl
    case arrowArgument name => exact order (e.types name) a
    case arrowResult child => exact ib [] child
  case mask extra a ia =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have renamed : observation f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (maskStep _ _ _ _ _ _ renamed).trans
        ((ia (m++extra) o).trans (maskStep _ _ _ _ _ _ h).symm)

private theorem moveOrder (rank : Nat)
    (same : ∀ e t o, ProbeAt rowLe rank (environment f e) (ty f t) (observation f o) ↔
      ProbeAt rowLe rank e t o) (a b : T) :
    (∀ e o, ProbeAt rowLe rank e (ty f b) o → ProbeAt rowLe rank e (ty f a) o) ↔
      ∀ e o, ProbeAt rowLe rank e b o → ProbeAt rowLe rank e a o := by
  constructor
  · intro all e o seen
    exact (same e a o).mp (all (environment f e) (observation f o) ((same e b o).mpr seen))
  · intro all e o seen
    let E := environment f e
    let O := observation f o
    have useB := same E b O
    have useA := same E a O
    have envEq : environment f E = e := environment_twice f inv e
    have obsEq : observation f O = o := observation_twice f inv o
    rw [envEq,obsEq] at useB useA
    exact useA.mpr (all E O (useB.mp seen))

theorem probe (rank : Nat) (e : Env) (t : T) (o : Obs) :
    ProbeAt rowLe rank (environment f e) (ty f t) (observation f o) ↔
      ProbeAt rowLe rank e t o := by
  induction rank generalizing e t o with
  | zero => exact step f inv e _ _ (fun _ _ => Iff.rfl) [] t o
  | succ rank ih => exact step f inv e _ _ (moveOrder f inv rank ih) [] t o

theorem order (rank : Nat) (a b : T) :
    ProducerLeAt rowLe rank (ty f a) (ty f b) ↔ ProducerLeAt rowLe rank a b := by
  rw [producerLeAt_iff_probe,producerLeAt_iff_probe]
  exact moveOrder f inv rank (probe f inv rank) a b

end Yulang.I143.C681.TagEquivariance
