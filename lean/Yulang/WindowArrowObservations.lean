import Yulang.WindowArrowSimulation

/-!
# Finite observations in both directions

Internal steps need not match one for one. The last observation before
the next external input does, including its complete higher-order payload
and continuation. Repeated interactions are compared without assuming
that the client or the responder is well typed. This includes reaching
a failure after receiving an inappropriate response.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

variable {n : Nat} {Key Atom : Type}

def Terminal : Head n Key Atom → Prop
  | .step _ => False
  | _ => True

variable [DecidableEq Key] {M : Machine n Key Atom}

/-- The fast machine runs independently, without decoding its states. -/
inductive Reaches (M : Machine n Key Atom) :
    State n Key Atom → Pulse n Key Atom → Prop
  | now {s p} : tick M s = p → Reaches M s p
  | step {s t p} : tick M s = .step t → Reaches M t p → Reaches M s p

theorem Shows.extend {x y : Job n Key Atom} {h : Head n Key Atom}
    (preludeSteps : Shows M x (.step y)) (tail : Shows M y h) : Shows M x h := by
  generalize hh : Head.step y = z at preludeSteps
  induction preludeSteps with
  | here he => exact .later (he.trans hh.symm) tail
  | later he _ ih => exact .later he (ih hh)

theorem Reaches.project {s : State n Key Atom} {p : Pulse n Key Atom}
    (path : Reaches M s p) : Shows M s.read p.read := by
  induction path with
  | @now s p head =>
    rw [← head]
    exact tick_exact _ _
  | @step s t _ head _ ih =>
    have motion := tick_exact M s
    rw [head, Pulse.read] at motion
    exact motion.extend ih

/-- Induct on the actual slow execution, shortening the simulation witness
when a request passes a frame and advancing both at an ordinary step. -/
theorem Shows.reflect {x : Job n Key Atom} {h : Head n Key Atom}
    (path : Shows M x h) (terminal : Terminal h)
    (s : State n Key Atom) (first : Shows M x (tick M s).read) :
    ∃ p, Reaches M s p ∧ p.read = h := by
  induction path generalizing s with
  | here e =>
    cases first with
    | here f => exact ⟨_,.now rfl,f.symm.trans e⟩
    | later f _ =>
      rw [← e, f] at terminal
      contradiction
  | later e _ ih =>
    cases first with
    | here f =>
      rw [e] at f
      cases eq : tick M s <;> rw [eq, Pulse.read] at f <;> try contradiction
      rename_i t
      cases Head.step.inj f
      obtain ⟨p,tail,matchHead⟩ := ih terminal t (tick_exact M t)
      exact ⟨p,.step eq tail,matchHead⟩
    | later f rest =>
      cases Head.step.inj (f.symm.trans e)
      exact ih terminal s rest

theorem terminal_iff (s : State n Key Atom) {h : Head n Key Atom} (terminal : Terminal h) :
    Shows M s.read h ↔ ∃ p, Reaches M s p ∧ p.read = h := by
  refine ⟨fun path => path.reflect terminal s (tick_exact M s),?_⟩
  rintro ⟨p,path,rfl⟩
  exact path.project

theorem failure_iff (s : State n Key Atom) :
    Shows M s.read .error ↔ Reaches M s .error := by
  constructor
  · intro fail
    obtain ⟨p,path,eq⟩ := (terminal_iff s (M := M) (h := .error) trivial).mp fail
    cases p <;> rw [Pulse.read] at eq <;> first | contradiction | exact path
  · intro path
    exact path.project

/-- A surrounding context may also inspect a higher-order result or
payload by application. Applying the continuation as a function first
runs an argument job, unlike supplying an already computed answer. -/
inductive Action (Value Argument : Type) where
  | answer (v : Value)
  | callResult (x : Argument)
  | callPayload (x : Argument)
  | callResume (x : Argument)

abbrev Input (n : Nat) (Key Atom : Type) := Action (Object n Key Atom) (Job n Key Atom)

abbrev Feed (n : Nat) (Key Atom : Type) := Action (Item n Key Atom) (Work n Key Atom)

def decode : Feed n Key Atom → Input n Key Atom
  | .answer v => .answer v.read
  | .callResult x => .callResult x.read
  | .callPayload x => .callPayload x.read
  | .callResume x => .callResume x.read

def translate : Input n Key Atom → Feed n Key Atom
  | .answer v => .answer (encode v)
  | .callResult x => .callResult (load x)
  | .callPayload x => .callPayload (load x)
  | .callResume x => .callResume (load x)

omit [DecidableEq Key] in
theorem decode_translate (i : Input n Key Atom) : decode (translate i) = i := by
  cases i <;> simp [translate, decode, read_load, read_encode]

variable (M : Machine n Key Atom)

def interact : Head n Key Atom → Input n Key Atom → Option (Job n Key Atom)
  | .request _ _ k, .answer v => some (plug k v)
  | .done v, .callResult x => some (ArrowPackets.call M v x)
  | .request _ d _, .callPayload x => some (ArrowPackets.call M d x)
  | .request _ _ k, .callResume x => some (ArrowPackets.call M (.resume k) x)
  | _, _ => none

def feed : Pulse n Key Atom → Feed n Key Atom → Option (State n Key Atom)
  | .request _ _ k, .answer v => some (reply k v)
  | .done v, .callResult x => some ⟨call M v x, []⟩
  | .request _ d _, .callPayload x => some ⟨call M d x, []⟩
  | .request _ _ k, .callResume x => some ⟨call M (.resume k) x, []⟩
  | _, _ => none

omit [DecidableEq Key] in
theorem read_fresh (x : Work n Key Atom) : (State.mk x []).read = x.read := rfl

omit [DecidableEq Key] in
theorem interact_eq (p : Pulse n Key Atom) (f : Feed n Key Atom) :
    (feed M p f).map State.read = interact M p.read (decode f) := by
  cases p <;> cases f <;>
    simp [feed, interact, Pulse.read, decode, read_fresh, call_eq, reply_empty, Item.read, saved]

abbrev Transcript (n : Nat) (Key Atom : Type) := List (Head n Key Atom × Input n Key Atom)

/-- At each turn retain the entire observation and the chosen action.
Stopping at an unanswered request does not require any answer to exist. -/
def Reference : Transcript n Key Atom → Job n Key Atom → Head n Key Atom → Prop
  | [], x, h => Terminal h ∧ Shows M x h
  | (h,i) :: rest, x, z => Terminal h ∧ Shows M x h ∧
      ∃ y, interact M h i = some y ∧ Reference rest y z

def Dialogue : Transcript n Key Atom → State n Key Atom → Head n Key Atom → Prop
  | [], s, h => Terminal h ∧ ∃ p, Reaches M s p ∧ p.read = h
  | (h,i) :: rest, s, z => Terminal h ∧
      ∃ p f t, Reaches M s p ∧ p.read = h ∧ decode f = i ∧
        feed M p f = some t ∧ Dialogue rest t z

theorem dialogue_iff (log : Transcript n Key Atom) (s : State n Key Atom)
    (z : Head n Key Atom) : Dialogue M log s z ↔ Reference M log s.read z := by
  induction log generalizing s with
  | nil =>
    rw [Dialogue, Reference]
    exact and_congr_right fun fin => (terminal_iff _ fin).symm
  | cons turn rest ih =>
    obtain ⟨h,i⟩ := turn
    rw [Dialogue, Reference]
    constructor
    · rintro ⟨fin,p,f,t,path,rfl,rfl,action,tail⟩
      refine ⟨fin,path.project,t.read,?_,(ih t).mp tail⟩
      rw [← interact_eq, action]
      rfl
    · rintro ⟨fin,path,y,action,tail⟩
      obtain ⟨p,path',rfl⟩ := (terminal_iff _ fin).mp path
      have eq := interact_eq M p (translate i)
      rw [decode_translate, action] at eq
      obtain ⟨t,head,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨fin,p,translate i,t,path',rfl,decode_translate i,head,(ih t).mpr tail⟩

theorem start_iff (x : Job n Key Atom) (log : Transcript n Key Atom) (z : Head n Key Atom) :
    Dialogue M log (start x) z ↔ Reference M log x z := by
  rw [dialogue_iff, start_eq]

/-- Having no finite observation is invariant too. Neither machine
returns a cutoff or assumes termination of a recursive computation. -/
theorem silent_iff (s : State n Key Atom) :
    (¬ ∃ p, Reaches M s p ∧ Terminal p.read) ↔
      (¬ ∃ h, Shows M s.read h ∧ Terminal h) := by
  apply not_congr
  constructor
  · rintro ⟨p,path,fin⟩
    exact ⟨_,path.project,fin⟩
  · rintro ⟨h,path,fin⟩
    obtain ⟨p,fast,rfl⟩ := (terminal_iff _ fin).mp path
    exact ⟨p,fast,fin⟩

end Yulang.UnifiedInference.ArrowPackets.Windows
