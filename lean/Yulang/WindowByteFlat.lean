import Yulang.WindowByteAssurance

/-!
# A pulse is independent of the placement of seams

The ordinary machine crosses at most one non-catching frame in a
transition. A window machine may cross many in one pulse. Its precise
pulse boundary can nevertheless be defined on the ordinary job alone.
Thus restoring a private buffer as a separate window cannot change
even the suspended computation after a prescribed budget of pulses.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Flat

open Directed (Occurrence Capturable)
open Windows (attach attach_one attach_append)
open Windows.Image (Word)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key]

/-- The remaining frames are in pop order. The saved prefix is in
restore order. Neither list contains seams. -/
def scan (m : Occurrence n Key) (d : Object n Key Atom) (k : List (Frame n Key Atom)) :
    List (Frame n Key Atom) → Head n Key Atom
  | [] => .request m d k
  | f :: s =>
    match f with
    | .boundary b => scan (b.transform m) d (f::k) s
    | .handle key _ arm env =>
      if Capturable [key] m then
        .step (attach s.reverse (.eval arm (.value d :: .value (.resume k) :: env)))
      else scan m d (f::k) s
    | _ => scan m d (f::k) s

variable (M : Machine n Key Atom)

/-- `outer` is in restore order. Only request propagation can absorb
several ordinary transitions. -/
def pulse (x : Job n Key Atom) (outer : List (Frame n Key Atom)) : Head n Key Atom :=
  match x with
  | .chain y f => pulse y (outer ++ [f])
  | .ask m d k => scan m d k outer.reverse
  | .value .. | .eval .. | .fix .. | .code .. | .stuck | .abort .. => next M (attach outer x)

theorem attached (fs outer : List (Frame n Key Atom)) (x : Job n Key Atom) :
    pulse M (attach fs x) outer = pulse M x (outer ++ fs) := by
  induction fs generalizing outer with
  | nil => rw [List.append_nil]; rfl
  | cons f fs ih =>
    change pulse M (.chain (attach fs x) f) outer = _
    rw [pulse,ih,List.append_assoc,List.singleton_append]

def Ordinary : Frame n Key Atom → Prop
  | .boundary .. | .handle .. => False
  | _ => True

theorem skip (ps outer : List (Frame n Key Atom)) (m : Occurrence n Key)
    (d : Object n Key Atom) (k : List (Frame n Key Atom))
    (plain : ∀ p ∈ ps, Ordinary p) :
    scan m d k (ps.reverse ++ outer) = scan m d (ps ++ k) outer := by
  induction ps generalizing outer with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih]
    · have here := plain p (by simp)
      cases p <;> first | rfl | simp [Ordinary] at here
    · exact fun g mem => plain g (List.mem_cons_of_mem _ mem)

open Windows (Item Stack Work Plain Wall Segment State Pulse saved active dispatch
  Selection saved_inside saved_cons active_cons active_push)

/-- Descriptors beginning with ordinary frames and empty seams are
both erased by the same equation. -/
theorem dispatch_eq (m : Occurrence n Key) (d : Item n Key Atom)
    (k s : Stack n Key Atom) :
    ((dispatch m k s).act d).read = scan m d.read (saved k) (active s).reverse := by
  induction s generalizing m k with
  | nil => rfl
  | cons g s ih =>
    obtain ⟨ps,h⟩ := g
    have no : ∀ p ∈ (ps.map Plain.read).reverse,
        Ordinary p := by
      intro p mem
      rw [List.mem_reverse,List.mem_map] at mem
      obtain ⟨f,_,rfl⟩ := mem
      cases f <;> simp [Plain.read,Ordinary]
    rw [active_cons,Segment.read,← List.append_assoc,List.reverse_append,skip _ _ _ _ _ no]
    cases h with
    | seam =>
      simp only [dispatch,Wall.read,Option.toList_none,List.append_nil,ih,saved_cons,
        Segment.read,List.nil_append]
    | boundary b =>
      simp only [dispatch,Wall.read,Option.toList_some,List.reverse_append,List.reverse_singleton,
        List.nil_append,ih,saved_cons,Segment.read,List.cons_append,scan]
    | handle i ret arm env =>
      simp only [dispatch,Wall.read,Option.toList_some,List.reverse_append,List.reverse_singleton,
        List.singleton_append,scan]
      split
      · simp only [Selection.act,Pulse.read,State.read,Work.read,Item.read,List.map_cons,
          ← Windows.saved_eq,saved_inside,List.reverse_reverse]
      · simp only [ih,saved_cons,Segment.read,Wall.read,Option.toList_some,
          List.cons_append,List.nil_append]

theorem focus_eq (x : Work n Key Atom) (s : Stack n Key Atom) :
    (Windows.focus M x s).read = pulse M x.read (active s) := by
  cases x with
  | value v =>
    rw [Work.read,pulse,Windows.focus,Windows.complete_exact]
  | ask m d k =>
    rw [Work.read,pulse,Windows.focus,dispatch_eq]
    rfl
  | eval e env =>
    rw [Work.read,pulse,Windows.focus,Pulse.read,State.read,Windows.enter_eq]
    exact (Windows.lift_step M _ (by rw [next])).symm
  | code p env =>
    cases p <;> simp only [Work.read,pulse,Windows.focus,Pulse.read,State.read,
      active_push,attach_one,Plain.read] <;>
      exact (Windows.lift_step M _ (by rw [next])).symm
  | fix rhs env =>
    simp only [Work.read,pulse,Windows.focus,Pulse.read,State.read,List.map_cons]
    exact (Windows.lift_step M _ (by rw [next])).symm
  | frame y p =>
    rw [Work.read,pulse,Windows.focus,focus_eq y _,active_push]
  | «seal» y h =>
    rw [Work.read,Windows.focus,focus_eq y _,active_cons]
    cases h <;> simp [Segment.read,Wall.read,Windows.fill,pulse]
  | stuck =>
    rw [Work.read,pulse,Windows.focus,Pulse.read]
    exact (Windows.lift_error M _ (by rw [next])).symm
  | abort a =>
    rw [Work.read,pulse,Windows.focus]
    split
    next str => exact (Windows.lift_abort M _ (by simp [next,str])).symm
    next bad => exact (Windows.lift_error M _ (by simp [next,bad])).symm

def drive : Nat → Job n Key Atom → Head n Key Atom
  | 0, j => pulse M j []
  | m+1, j =>
    match pulse M j [] with
    | .step t => drive m t
    | observation => observation

open Windows
variable (R : Bytecode.Runtime n Key)

theorem tick_eq (s : Bytecode.State n Key) :
    (Bytecode.tick R s).tree.read = pulse (Image.machine R.tree.lib) s.tree.read [] := by
  rw [Bytecode.tick_eq,Image.tick_eq,Windows.tick,focus_eq,State.read,attached,List.nil_append]

theorem drive_eq (extra : Nat) (s : Bytecode.State n Key) :
    (Bytecode.drive R extra s).tree.read = drive (Image.machine R.tree.lib) extra s.tree.read := by
  induction extra generalizing s with
  | zero => exact tick_eq R s
  | succ m ih =>
    rw [Bytecode.drive,drive,← tick_eq]
    cases Bytecode.tick R s with
    | step t => exact ih t
    | _ => rfl

theorem congr (extra : Nat) (s t : Bytecode.State n Key)
    (same : s.tree.read = t.tree.read) :
    (Bytecode.drive R extra s).tree.read = (Bytecode.drive R extra t).tree.read := by
  rw [drive_eq,drive_eq,same]

end Yulang.UnifiedInference.ArrowPackets.Flat
