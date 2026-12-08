import Yulang.I145TailActualSourceC697

/-! Effect-row automorphisms preserve every test of the finite contextual
type order. The argument environments and demanded rows both move; it
would be incorrect to act only on the two exported outer arrow rows. -/
namespace Yulang.I145.C697.RowSymmetry

open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)

abbrev T := CommonFinite.Ty Row
abbrev Obs := CommonFinite.Observation Row
abbrev Env := CommonFinite.Environment Row

def finite (f : Row → Row) : T → T
  | .union a b => .union (finite f a) (finite f b)
  | .inter a b => .inter (finite f a) (finite f b)
  | .pair a b => .pair (finite f a) (finite f b)
  | .record i a b => .record i (finite f a) (finite f b)
  | .recordDefault i a b => .recordDefault i (finite f a) (finite f b)
  | .variant i a => .variant i (finite f a)
  | .arrow a ri b ro => .arrow (finite f a) (f ri) (finite f b) (f ro)
  | .mask is a => .mask is (finite f a)
  | t => t

def obs (f : Row → Row) : Obs → Obs
  | .pairFirst o => .pairFirst (obs f o)
  | .pairLast o => .pairLast (obs f o)
  | .field i o => .field i (obs f o)
  | .optional i o => .optional i (obs f o)
  | .variant i o => .variant i (obs f o)
  | .arrowResult o => .arrowResult (obs f o)
  | .arrowInputRow r => .arrowInputRow (f r)
  | .arrowOutputRow r => .arrowOutputRow (f r)
  | o => o

def env (f : Row → Row) (e : Env) : Env :=
  ⟨fun i => finite f (e.types i),e.roles⟩

variable (f : Row → Row) (inv : ∀ r, f (f r) = r)
include inv

theorem finite_twice (t : T) : finite f (finite f t) = t := by
  induction t <;> simp [finite, *]

theorem obs_twice (o : Obs) : obs f (obs f o) = o := by
  induction o <;> simp [obs, *]

theorem env_twice (e : Env) : env f (env f e) = e := by
  obtain ⟨v,r⟩ := e
  exact congrArg (fun x => CommonFinite.Environment.mk x r) (funext fun j => finite_twice f inv _)

omit inv in
private theorem isTrivial (o : Obs) : obs f o = .trivial ↔ o = .trivial := by
  cases o <;> simp [obs]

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

omit inv in
theorem step (preserves : ∀ a b, rowLe (f a) (f b) ↔ rowLe a b)
    (e : Env) (p p' : T → T → Prop)
    (order : ∀ a b, p' (finite f a) (finite f b) ↔ p a b)
    (m : List Nat) (t : T) (o : Obs) :
    MaskedProbeStep rowLe (env f e) p' m (finite f t) (obs f o) ↔
      MaskedProbeStep rowLe e p m t o := by
  induction t generalizing m o
  case base => cases o <;> rfl
  case bottom => cases o <;> rfl
  case top => cases o <;> rfl
  case union a b ia ib =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have moved : obs f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (unionStep _ _ _ _ _ _ moved).trans
        ((and_congr (ia m o) (ib m o)).trans (unionStep _ _ _ _ _ _ h).symm)
  case inter a b ia ib =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have moved : obs f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (interStep _ _ _ _ _ _ moved).trans
        ((or_congr (ia m o) (ib m o)).trans (interStep _ _ _ _ _ _ h).symm)
  case pair a b ia ib =>
    cases o <;> try rfl
    case pairFirst child => exact ia [] child
    case pairLast child => exact ib [] child
  case emptyRecord =>
    cases o <;> try rfl
    case optional k child => exact isTrivial f child
  case exactEmpty =>
    cases o <;> try rfl
    case optional k child => exact or_congr Iff.rfl (isTrivial f child)
  case record key a b ia ib =>
    cases o <;> try rfl
    case field label child =>
      simp only [finite,obs,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,obs] using ia [] child
      · simpa only [h,ite_false,obs] using ib m (.field label child)
    case optional label child =>
      simp only [finite,obs,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,obs] using ia [] child
      · simpa only [h,ite_false,obs] using or_congr (ib m (.optional label child)) (isTrivial f child)
  case recordDefault key a b ia ib =>
    cases o <;> try rfl
    case field label child =>
      simp only [finite,obs,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,obs] using
          and_congr (ia m (.optional label child)) (or_congr (ia m (.field label .trivial)) (ib [] child))
      · simpa only [h,ite_false,obs] using ia m (.field label child)
    case optional label child =>
      simp only [finite,obs,MaskedProbeStep]
      by_cases h : label = key ∧ key ∉ m
      · simpa only [ite_eq_left h,obs] using or_congr
          (and_congr (ia m (.optional label child)) (or_congr (ia m (.field label .trivial)) (ib [] child)))
          (isTrivial f child)
      · simpa only [h,ite_false,obs] using or_congr (ia m (.optional label child)) (isTrivial f child)
  case variant key a ia =>
    cases o <;> try rfl
    case variant label child => exact and_congr Iff.rfl (ia [] child)
  case arrow a ri b ro ia ib =>
    cases o <;> try rfl
    case arrowArgument name => exact order (e.types name) a
    case arrowResult child => exact ib [] child
    case arrowInputRow expected => exact preserves expected ri
    case arrowOutputRow expected => exact preserves ro expected
  case mask extra a ia =>
    by_cases h : o = .trivial
    · subst o; rfl
    · have moved : obs f o ≠ .trivial := fun t => h ((isTrivial f o).mp t)
      exact (maskStep _ _ _ _ _ _ moved).trans
        ((ia (m++extra) o).trans (maskStep _ _ _ _ _ _ h).symm)

private theorem moveOrder (rank : Nat)
    (same : ∀ e t o, ProbeAt rowLe rank (env f e) (finite f t) (obs f o) ↔
      ProbeAt rowLe rank e t o) (a b : T) :
    (∀ e o, ProbeAt rowLe rank e (finite f b) o → ProbeAt rowLe rank e (finite f a) o) ↔
      ∀ e o, ProbeAt rowLe rank e b o → ProbeAt rowLe rank e a o := by
  constructor
  · intro all e o seen
    exact (same e a o).mp (all (env f e) (obs f o) ((same e b o).mpr seen))
  · intro all e o seen
    have useB := same (env f e) b (obs f o)
    have useA := same (env f e) a (obs f o)
    rw [env_twice f inv,obs_twice f inv] at useB useA
    exact useA.mpr (all _ _ (useB.mp seen))

theorem probe (preserves : ∀ a b, rowLe (f a) (f b) ↔ rowLe a b)
    (rank : Nat) (e : Env) (t : T) (o : Obs) :
    ProbeAt rowLe rank (env f e) (finite f t) (obs f o) ↔
      ProbeAt rowLe rank e t o := by
  induction rank generalizing e t o with
  | zero => exact step f preserves e _ _ (fun _ _ => Iff.rfl) [] t o
  | succ rank ih => exact step f preserves e _ _ (moveOrder f inv rank ih) [] t o

theorem finite_order (preserves : ∀ a b, rowLe (f a) (f b) ↔ rowLe a b)
    (rank : Nat) (a b : T) :
    ProducerLeAt rowLe rank (finite f a) (finite f b) ↔ ProducerLeAt rowLe rank a b := by
  rw [producerLeAt_iff_probe,producerLeAt_iff_probe]
  exact moveOrder f inv rank (probe f inv preserves rank) a b

end Yulang.I145.C697.RowSymmetry
