import Yulang.WindowArrowImage
import Yulang.WindowArrowObservations

/-!
# Running the code image and exchanging higher-order packets

A driver may suspend after any positive number of pulses. Its suspended
state is the actual remaining computation, independent of how the budget
was partitioned. Terminal observations agree in both directions with the
unbounded ordinary machine, including errors and unknown addresses.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image

variable {n : Nat} {Key : Type} [DecidableEq Key] (R : Runtime n Key)

/-- Take one pulse and up to `extra` more, stopping at the first visible
observation. A step carries the entire pending state for a later call. -/
def drive : Nat → State n Key Word → Pulse n Key Word
  | 0, s => tick R s
  | extra + 1, s =>
    match tick R s with
    | .step t => drive extra t
    | observation => observation

def continueWith (extra : Nat) : Pulse n Key Word → Pulse n Key Word
  | .step t => drive R extra t
  | observation => observation

theorem split (a b : Nat) (s : State n Key Word) :
    drive R (a + b + 1) s = continueWith R b (drive R a s) := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add, drive, drive]
    cases tick R s <;> rfl
  | succ a ih =>
    simp only [Nat.succ_add, drive]
    cases tick R s with
    | step t => exact ih t
    | _ => rfl

theorem drive_exact (extra : Nat) (s : State n Key Word) :
    Shows (machine R.lib) s.read (drive R extra s).read := by
  induction extra generalizing s with
  | zero => exact tick_exact _ _
  | succ n ih =>
    have h := tick_exact R s
    rw [drive]
    cases e : tick R s <;> rw [e] at h
    · exact h
    · exact h
    · exact h.extend (ih _)
    · exact h
    · exact h

private theorem reflect {x : Job n Key Word} {h : Head n Key Word}
    (path : Shows (machine R.lib) x h) (fin : Terminal h)
    (s : State n Key Word) (first : Shows (machine R.lib) x (tick R s).read) :
    ∃ extra, (drive R extra s).read = h := by
  induction path generalizing s with
  | here e =>
    cases first with
    | here f => exact ⟨0,f.symm.trans e⟩
    | later f _ =>
      rw [← e,f] at fin
      contradiction
  | later e _ ih =>
    cases first with
    | here f =>
      rw [e] at f
      cases eq : tick R s <;> rw [eq,Pulse.read] at f <;> try contradiction
      rename_i t
      cases Head.step.inj f
      obtain ⟨m,tail⟩ := ih fin t (tick_exact R t)
      exact ⟨m + 1,by rw [drive,eq]; exact tail⟩
    | later f rest =>
      cases Head.step.inj (f.symm.trans e)
      exact ih fin s rest

theorem terminal_iff (s : State n Key Word) {h : Head n Key Word} (fin : Terminal h) :
    Shows (machine R.lib) s.read h ↔ ∃ extra, (drive R extra s).read = h := by
  constructor
  · intro path
    exact reflect R path fin s (tick_exact R s)
  · rintro ⟨m,rfl⟩
    exact drive_exact R m s

theorem failure_iff (s : State n Key Word) :
    Shows (machine R.lib) s.read .error ↔ ∃ extra, drive R extra s = .error := by
  rw [terminal_iff R s (h := .error) trivial]
  apply exists_congr
  intro extra
  cases drive R extra s <;> simp [Pulse.read]

theorem silent_iff (s : State n Key Word) :
    (¬ ∃ h, Shows (machine R.lib) s.read h ∧ Terminal h) ↔
      ∀ extra, ∃ t, drive R extra s = .step t := by
  constructor
  · intro silent extra
    have dead : ¬ Terminal (drive R extra s).read :=
      fun visible => silent ⟨_,drive_exact R extra s,visible⟩
    cases eq : drive R extra s <;> rw [eq, Pulse.read] at dead <;>
      first | exact ⟨_,rfl⟩ | exact (dead trivial).elim
  · rintro running ⟨h,path,fin⟩
    obtain ⟨m,rfl⟩ := (terminal_iff R s fin).mp path
    obtain ⟨t,eq⟩ := running m
    rw [eq,Pulse.read,Terminal] at fin
    exact fin

/-- Already represented fast objects and jobs cross a turn boundary
directly. A client can reuse a saved pulse with multiple feeds. -/
def feed : Pulse n Key Word → Feed n Key Word → Option (State n Key Word)
  | .request _ _ k, .answer v => some (reply k v)
  | .done v, .callResult x => some ⟨call R v x, []⟩
  | .request _ d _, .callPayload x => some ⟨call R d x, []⟩
  | .request _ _ k, .callResume x => some ⟨call R (.resume k) x, []⟩
  | _, _ => none

omit [DecidableEq Key] in
theorem feed_eq (p : Pulse n Key Word) (f : Feed n Key Word) :
    (feed R p f).map State.read = interact (machine R.lib) p.read (decode f) := by
  cases p <;> cases f <;>
    simp [feed, interact, Pulse.read, decode, read_fresh, call_eq, reply_empty, Item.read, saved]

def Dialogue : Transcript n Key Word → State n Key Word → Head n Key Word → Prop
  | [], s, h => Terminal h ∧ ∃ m, (drive R m s).read = h
  | (h,i) :: rest, s, z => Terminal h ∧ ∃ m f t,
      (drive R m s).read = h ∧ decode f = i ∧ feed R (drive R m s) f = some t ∧
      Dialogue rest t z

theorem dialogue_iff (log : Transcript n Key Word) (s : State n Key Word)
    (z : Head n Key Word) :
    Dialogue R log s z ↔ Reference (machine R.lib) log s.read z := by
  induction log generalizing s with
  | nil =>
    rw [Dialogue, Reference]
    exact and_congr_right fun fin => (terminal_iff R _ fin).symm
  | cons turn rest ih =>
    obtain ⟨h,i⟩ := turn
    rw [Dialogue, Reference]
    constructor
    · rintro ⟨fin,m,f,t,rfl,rfl,action,tail⟩
      refine ⟨fin,drive_exact _ _ _,t.read,?_,(ih t).mp tail⟩
      rw [← feed_eq, action]
      rfl
    · rintro ⟨fin,path,y,action,tail⟩
      obtain ⟨m,rfl⟩ := (terminal_iff R _ fin).mp path
      have eq := feed_eq R (drive R m s) (translate i)
      rw [decode_translate, action] at eq
      obtain ⟨t,head,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨fin,m,translate i,t,rfl,decode_translate i,head,(ih t).mpr tail⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image
