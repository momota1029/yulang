import Yulang.WindowArrowMachine

/-!
# Simulation of the frame machine

Each pulse either exposes exactly the same result, request or failure as
the ordinary machine, or takes at least one ordinary step. A single pulse
may absorb several non-catching propagation steps. No typing, closure of
the program, arrival at a result or invariance of the host is assumed.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open Directed (Occurrence Capturable)

variable {n : Nat} {Key Atom : Type}

def attach (frames : List (Frame n Key Atom)) (j : Job n Key Atom) : Job n Key Atom :=
  frames.foldr (fun f x => .chain x f) j

theorem attach_append (outer inner : List (Frame n Key Atom)) (j : Job n Key Atom) :
    attach (outer ++ inner) j = attach outer (attach inner j) := by
  simp [attach]

theorem attach_one (outer : List (Frame n Key Atom)) (f : Frame n Key Atom) (j : Job n Key Atom) :
    attach (outer ++ [f]) j = attach outer (.chain j f) := attach_append _ _ _

def State.read (s : State n Key Atom) := attach (active s.stack) s.focus.read

def Pulse.read : Pulse n Key Atom → Head n Key Atom
  | .done x => .done x.read
  | .request m d k => .request m d.read (saved k)
  | .step s => .step s.read
  | .error => .error
  | .abort a => .abort a

theorem start_eq (j : Job n Key Atom) : (start j).read = j := by
  simp [start, State.read, active, saved, attach, read_load]

theorem reply_eq (k : Stack n Key Atom) (v : Item n Key Atom) (s : Stack n Key Atom) :
    (reply k v s).read = attach (active s) (plug (saved k) v.read) := by
  simp only [reply, State.read, Work.read, active_restore, attach_append]
  rfl

theorem reply_empty (k : Stack n Key Atom) (v : Item n Key Atom) :
    (reply k v).read = plug (saved k) v.read := reply_eq k v []

theorem lookup_eq (i : Nat) (v : Item n Key Atom) :
    (v.lookup i).map Item.read = v.read.lookup i := by
  cases v <;> simp only [Item.lookup, Item.read, Object.lookup, Option.map_none]
  split <;> simp only [Option.map_some, lookup_eq]

theorem enter_eq (env : List (Work n Key Atom)) (e : Term n Key Atom) :
    (enter env e).read = ArrowPackets.enter (env.map Work.read) e := by
  cases e <;> simp [enter, ArrowPackets.enter, Work.read, Plain.read, Item.read,
    Wall.read, fill]
  rename_i i
  cases env[i]? <;> simp [Work.read]

variable (M : Machine n Key Atom)

theorem call_eq (v : Item n Key Atom) (x : Work n Key Atom) :
    (call M v x).read = ArrowPackets.call M v.read x.read := by
  cases v <;> simp [call, ArrowPackets.call, Item.read, Work.read,
    Plain.read, read_load]

theorem accept_eq (outer : Stack n Key Atom) (p : Plain n Key Atom) (v : Item n Key Atom) :
    (accept M outer p v).read = attach (active outer) (ArrowPackets.accept M p.read v.read) := by
  cases p with
  | branch y z =>
    cases v <;> simp [accept, State.read, ArrowPackets.accept, Plain.read, Item.read, Work.read]
    split <;> rfl
  | fst | snd | abort =>
    cases v <;> simp [accept, State.read, ArrowPackets.accept, Plain.read, Item.read, Work.read]
  | field i =>
    simp only [accept, State.read, ArrowPackets.accept, Plain.read, ← lookup_eq]
    cases v.lookup i <;> simp [Work.read]
  | resume => simp [accept, ArrowPackets.accept, Plain.read, reply_eq, saved]
  | _ => simp [accept, State.read, ArrowPackets.accept, Plain.read, Item.read, Work.read,
           active_push, attach_one, call_eq]

variable [DecidableEq Key]

/-- Zero or more silent steps, followed by one observation. When the
observation is itself a step there is at least one step in all. -/
inductive Shows : Job n Key Atom → Head n Key Atom → Prop
  | here {x h} : next M x = h → Shows x h
  | later {x y h} : next M x = .step y → Shows y h → Shows x h

theorem lift_step (frames : List (Frame n Key Atom)) {x y : Job n Key Atom}
    (h : next M x = .step y) : next M (attach frames x) = .step (attach frames y) := by
  induction frames with
  | nil => exact h
  | cons f fs ih =>
    change next M (.chain (attach fs x) f) = .step (.chain (attach fs y) f)
    rw [next, ih, ArrowPackets.push]

theorem lift_error (frames : List (Frame n Key Atom)) {x : Job n Key Atom}
    (h : next M x = .error) : next M (attach frames x) = .error := by
  induction frames with
  | nil => exact h
  | cons f fs ih =>
    change next M (.chain (attach fs x) f) = .error
    rw [next, ih, ArrowPackets.push]

theorem lift_abort (frames : List (Frame n Key Atom)) {x : Job n Key Atom} {msg : Atom}
    (h : next M x = .abort msg) : next M (attach frames x) = .abort msg := by
  induction frames with
  | nil => exact h
  | cons f fs ih =>
    change next M (.chain (attach fs x) f) = .abort msg
    rw [next, ih, ArrowPackets.push]

theorem plain_step (p : Plain n Key Atom) (m : Occurrence n Key) (d : Object n Key Atom)
    (k : List (Frame n Key Atom)) :
    next M (.chain (.ask m d k) p.read) = .step (.ask m d (p.read :: k)) := by
  rw [next, next, ArrowPackets.push]
  cases p <;> simp [Plain.read, route]

/-- Traversing a block of ordinary frames one at a time exposes the
same continuation as retaining a single reference to the whole block. -/
theorem skip_plain (ps : List (Plain n Key Atom)) (outer : List (Frame n Key Atom))
    (m : Occurrence n Key) (d : Object n Key Atom) (k : List (Frame n Key Atom))
    {h : Head n Key Atom}
    (after : Shows M (attach outer (.ask m d ((ps.map Plain.read).reverse ++ k))) h) :
    Shows M (attach (outer ++ (ps.map Plain.read).reverse) (.ask m d k)) h := by
  induction ps generalizing k with
  | nil => simpa using after
  | cons p ps ih =>
    rw [List.map_cons, List.reverse_cons, ← List.append_assoc, attach_one]
    apply Shows.later (lift_step M _ (plain_step M p m d k))
    apply ih
    simpa using after

omit [DecidableEq Key] in
theorem saved_cons (g : Segment n Key Atom) (k : Stack n Key Atom) :
    saved (g :: k) = g.read ++ saved k := rfl

theorem dispatch_exact (m : Occurrence n Key) (d : Item n Key Atom)
    (k s : Stack n Key Atom) :
    Shows M (attach (active s) (.ask m d.read (saved k))) ((dispatch m k s).act d).read := by
  induction s generalizing k m with
  | nil =>
    apply Shows.here
    simp [active, saved, attach, next, dispatch, Selection.act, Pulse.read]
  | cons g s ih =>
    obtain ⟨ps,h⟩ := g
    rw [active_cons, Segment.read, ← List.append_assoc]
    apply skip_plain
    cases h with
    | seam =>
      rw [Wall.read, Option.toList_none, List.append_nil, dispatch]
      simpa only [saved_cons, Segment.read, Wall.read, Option.toList_none, List.nil_append]
        using ih m (.block ps .seam :: k)
    | boundary b =>
      rw [Wall.read, Option.toList_some, attach_one, dispatch]
      apply Shows.later (y := attach (active s)
        (.ask (b.transform m) d.read (saved (.block ps (.boundary b) :: k))))
      · apply lift_step
        simp [next, ArrowPackets.push, route, saved_cons, Segment.read, Wall.read]
      · exact ih _ _
    | handle key ret arm env =>
      rw [Wall.read, Option.toList_some, attach_one, dispatch]
      split
      next c =>
        apply Shows.here
        simp only [Selection.act, Pulse.read, State.read, Work.read, Item.read, List.map_cons,
          ← saved_eq, saved_inside]
        apply lift_step
        simp [next, ArrowPackets.push, route, c]
      next c =>
        apply Shows.later (y := attach (active s)
          (.ask m d.read (saved (.block ps (.handle key ret arm env) :: k))))
        · apply lift_step
          simp [next, ArrowPackets.push, route, saved_cons, Segment.read, Wall.read, c]
        · exact ih _ _

theorem complete_exact (v : Item n Key Atom) (s : Stack n Key Atom) :
    next M (attach (active s) (.value v.read)) = (complete M v s).read := by
  induction s with
  | nil => simp [active, saved, attach, next, complete, Pulse.read]
  | cons g s ih =>
    obtain ⟨ps,h⟩ := g
    cases ps with
    | nil =>
      cases h with
      | seam => simpa [complete, active_cons, Segment.read, Wall.read] using ih
      | boundary | handle =>
        simp [complete, active_cons, Segment.read, Wall.read, attach_one, Pulse.read,
          State.read, Work.read]
        apply lift_step
        simp [next, ArrowPackets.push, ArrowPackets.accept]
    | cons p ps =>
      rw [complete, Pulse.read, accept_eq]
      change next M (attach (active (push p (.block ps h :: s))) _) = _
      rw [active_push, attach_one]
      apply lift_step
      rw [next, next, ArrowPackets.push]

theorem focus_exact (x : Work n Key Atom) (s : Stack n Key Atom) :
    Shows M (attach (active s) x.read) (focus M x s).read := by
  cases x with
  | value v =>
    rw [Work.read, focus]
    exact Shows.here (complete_exact M _ _)
  | ask m d k =>
    rw [Work.read, focus]
    exact dispatch_exact M _ _ _ _
  | eval e env =>
    apply Shows.here
    simp only [focus, Pulse.read, State.read, Work.read, enter_eq]
    apply lift_step
    rw [next]
  | code program env =>
    cases program <;> apply Shows.here <;>
      simp [focus, Pulse.read, State.read, Work.read, active_push, attach_one, Plain.read] <;>
      apply lift_step <;> rw [next]
  | fix rhs env =>
    apply Shows.here
    simp only [focus, Pulse.read, State.read, Work.read, List.map_cons]
    apply lift_step
    rw [next]
  | frame y p =>
    rw [focus, Work.read, ← attach_one, ← active_push]
    exact focus_exact y _
  | «seal» y h =>
    rw [focus, Work.read]
    have eq : attach (active (.block [] h :: s)) y.read =
        attach (active s) (fill y.read h.read) := by
      cases h <;> simp [active_cons, Segment.read, Wall.read, attach_one, fill]
    rw [← eq]
    exact focus_exact y _
  | stuck =>
    rw [focus, Work.read, Pulse.read]
    exact Shows.here (lift_error M _ (by rw [next]))
  | abort a =>
    rw [focus, Work.read]
    apply Shows.here
    split
    next str => exact lift_abort M _ (by simp [next,str])
    next bad => exact lift_error M _ (by simp [next,bad])

theorem tick_exact (s : State n Key Atom) : Shows M s.read (tick M s).read :=
  focus_exact M _ _

end Yulang.UnifiedInference.ArrowPackets.Windows
