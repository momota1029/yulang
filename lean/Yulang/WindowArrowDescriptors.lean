import Yulang.WindowArrowMachine

/-!
# Exact contents and order of a suspended stack

Specify a cut independently by splitting a list into a traversable
prefix, the first capturable handler and its untouched suffix. Compare
the original segment descriptors themselves, including jobs inside
each frame. There is no erasure to the reference machine in this file.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open Directed (Occurrence Capturable)

variable {n : Nat} {Key Atom : Type}

theorem restore_order (k outer : Stack n Key Atom) :
    restore k outer = k.reverse ++ outer := by simp [restore]

def interior : List (Plain n Key Atom) → Stack n Key Atom
  | [] => []
  | p :: ps => [.block (p :: ps) .seam]

theorem restore_inside (ps : List (Plain n Key Atom)) (traversed k target : Stack n Key Atom) :
    restore (inside ps (traversed.reverse ++ k)) target =
      k.reverse ++ traversed ++ interior ps ++ target := by
  cases ps <;> simp [restore_order, inside, interior]

variable [DecidableEq Key]

/-- A candidate prefix must be traversable from the actual incoming
weight. It is illegal to pass an earlier matching, visible handler. -/
def pass (m : Occurrence n Key) : Segment n Key Atom → Option (Occurrence n Key)
  | .block _ .seam => some m
  | .block _ (.boundary b) => some (b.transform m)
  | .block _ (.handle key ..) => if Capturable [key] m then none else some m

def crosses (m : Occurrence n Key) (xs : Stack n Key Atom) := xs.foldlM pass m

def Cut (m : Occurrence n Key) (k s : Stack n Key Atom) :
    Selection n Key Atom → Nat → Prop
  | .escape m' k', p => crosses m s = some m' ∧ k' = s.reverse ++ k ∧ p = s.length
  | .caught k' arm env outer, p =>
    ∃ prior key ret ps atHandler,
      s = prior ++ .block ps (.handle key ret arm env) :: outer ∧
      crosses m prior = some atHandler ∧ Capturable [key] atHandler ∧
      k' = inside ps (prior.reverse ++ k) ∧ p = prior.length + 1

theorem cross_cons {m m' : Occurrence n Key} {g : Segment n Key Atom}
    (traversable : pass m g = some m') (s : Stack n Key Atom) :
    crosses m (g :: s) = crosses m' s := by
  simp [crosses, List.foldlM_cons, traversable]

theorem through {m m' : Occurrence n Key} {g : Segment n Key Atom}
    (traversable : pass m g = some m') (k s : Stack n Key Atom) :
    dispatch m k (g :: s) = dispatch m' (g :: k) s ∧
    probes m (g :: s) = probes m' s + 1 := by
  obtain ⟨ps,h⟩ := g
  cases h with
  | seam | boundary =>
    rw [pass] at traversable
    cases traversable
    simp [dispatch, probes]
  | handle key ret arm env =>
    rw [pass] at traversable
    split at traversable
    · contradiction
    next hidden =>
      cases traversable
      simp [dispatch, probes, hidden]

theorem Cut.cons {m m' : Occurrence n Key} {g : Segment n Key Atom}
    {k s : Stack n Key Atom} {a : Selection n Key Atom} {p : Nat}
    (tail : Cut m' (g :: k) s a p) (traversable : pass m g = some m') :
    Cut m k (g :: s) a (p + 1) := by
  cases a with
  | escape _ _ =>
    rw [Cut] at tail ⊢
    simpa [cross_cons traversable] using tail
  | caught k' arm env outer =>
    obtain ⟨prior,key,ret,ps,t,rfl,passable,hit,hk,hp⟩ := tail
    refine ⟨g :: prior,key,ret,ps,t,rfl,?_,hit,?_,?_⟩
    · rw [cross_cons traversable,passable]
    · simpa using hk
    · rw [hp,List.length_cons]

theorem dispatch_cut (m : Occurrence n Key) (k s : Stack n Key Atom) :
    Cut m k s (dispatch m k s) (probes m s) := by
  induction s generalizing m k with
  | nil => simp [dispatch, probes, Cut, crosses]
  | cons g s ih =>
    cases h : pass m g with
    | some m' =>
      obtain ⟨moved,cost⟩ := through h k s
      rw [moved,cost]
      exact (ih _ _).cons h
    | none =>
      obtain ⟨ps,w⟩ := g
      cases w with
      | seam | boundary => contradiction
      | handle key ret arm env =>
        rw [pass] at h
        split at h
        next hit =>
          simp only [dispatch, probes, hit, ite_true, Cut]
          exact ⟨[],key,ret,ps,m,rfl,rfl,hit,rfl,rfl⟩
        · contradiction

theorem through_prefix {m m' : Occurrence n Key} {prior : Stack n Key Atom}
    (free : crosses m prior = some m') (k s : Stack n Key Atom) :
    dispatch m k (prior ++ s) = dispatch m' (prior.reverse ++ k) s ∧
    probes m (prior ++ s) = prior.length + probes m' s := by
  induction prior generalizing k m with
  | nil =>
    have e : some m = some m' := free
    cases e
    simp
  | cons g prior ih =>
    cases h : pass m g with
    | none => simp [crosses, h] at free
    | some t =>
      rw [cross_cons h] at free
      obtain ⟨moved,cost⟩ := through h k (prior ++ s)
      obtain ⟨past,count⟩ := ih free (g :: k)
      simp [moved, cost, past, count, Nat.succ_add]

theorem cut_iff (m : Occurrence n Key) (k s : Stack n Key Atom)
    (a : Selection n Key Atom) (p : Nat) :
    Cut m k s a p ↔ dispatch m k s = a ∧ probes m s = p := by
  constructor
  · intro cutting
    cases a with
    | escape t k' =>
      obtain ⟨path,rfl,rfl⟩ := cutting
      simpa [dispatch,probes] using through_prefix path k []
    | caught k' arm env outer =>
      obtain ⟨prior,key,ret,ps,t,rfl,path,hit,rfl,rfl⟩ := cutting
      simpa [dispatch,probes,hit]
        using through_prefix path k (.block ps (.handle key ret arm env) :: outer)
  · rintro ⟨rfl,rfl⟩
    exact dispatch_cut _ _ _

/-- The same suspension can be installed on *any* new resumer. It keeps
all previously suspended segments and the skipped prefix. The matching
handler contributes only its interior, even when the same key is present
again in the suffix or in the new resumer. -/
theorem shallow_order {m : Occurrence n Key} {k s k' outer : Stack n Key Atom}
    {arm : Term n Key Atom} {env : List (Work n Key Atom)}
    (caught : dispatch m k s = .caught k' arm env outer) :
    ∃ prior key ret ps atHandler,
      s = prior ++ .block ps (.handle key ret arm env) :: outer ∧
      crosses m prior = some atHandler ∧ Capturable [key] atHandler ∧
      probes m s = prior.length + 1 ∧
      ∀ target, restore k' target = k.reverse ++ prior ++ interior ps ++ target := by
  have cut := dispatch_cut m k s
  rw [caught, Cut] at cut
  obtain ⟨prior,key,ret,ps,t,eq,path,hit,rfl,count⟩ := cut
  exact ⟨prior,key,ret,ps,t,eq,path,hit,count,restore_inside ps prior k⟩

end Yulang.UnifiedInference.ArrowPackets.Windows
