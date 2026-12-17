import Yulang.WindowArrowObservations
import Yulang.ArrowSafety

/-!
# Safety under steps, replies and calls into higher-order packets

A caller supplies an actual typed job when probing a function. No
inhabitant of the reply type is required when a path ends at a request.
The same packet or continuation may be used by arbitrarily many callers.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (Included emptyRow)
open OperationPackets (Interface)
open StructuralBase (Subtype)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key]
    {M : Machine n Key Atom} {σ : Interface n Key Atom}
    {c : CoreComp n Key}

/-- Preserve a real path of the frame machine up to the final observation
of a pulse. The term `next` in the conclusion can also be a failure. -/
theorem Shows.path {x y : Job n Key Atom} {h : Head n Key Atom}
    (obs : Shows M y h) (path : Walk M σ x y) :
    ∃ z, Walk M σ x z ∧ next M z = h := by
  induction obs with
  | here e => exact ⟨_,path,e⟩
  | later e _ ih => exact ih (.step path e)

/-- The analogue of `Walk`, keeping the fast states and their shared
segments throughout. -/
inductive Follows (M : Machine n Key Atom) (σ : Interface n Key Atom) :
    State n Key Atom → State n Key Atom → Prop where
  | refl : Follows M σ s s
  | step : Follows M σ s t → tick M t = .step u → Follows M σ s u
  | answer : Follows M σ s t → tick M t = .request m d k →
      Has M σ (σ.output m.key) w.read → Follows M σ s (reply k w)

variable {s t : State n Key Atom}

theorem Follows.project (path : Follows M σ s t) : Walk M σ s.read t.read := by
  induction path with
  | refl => exact .refl
  | step _ h ih =>
    obtain ⟨z,reach,head⟩ := (tick_exact M _).path ih
    rw [h, Pulse.read] at head
    exact .step reach head
  | answer _ h good ih =>
    obtain ⟨z,reach,head⟩ := (tick_exact M _).path ih
    rw [h, Pulse.read] at head
    rw [reply_empty]
    exact .answer reach head good

def Progress (M : Machine n Key Atom) (σ : Interface n Key Atom) (c : CoreComp n Key) :
    Pulse n Key Atom → Prop
  | .error => False
  | .abort a => M.tag a = .str
  | .step t => Typed M σ c t.read
  | .done v => Has M σ c.1 v.read
  | .request m d k =>
    c.2 m ∧ Has M σ (σ.input m.key) d.read ∧
    Has M σ (.arrow (σ.output m.key) emptyRow c.1 c.2) (Item.resume k).read ∧
    ∀ w : Item n Key Atom, Has M σ (σ.output m.key) w.read →
      Typed M σ c (reply k w).read

theorem progress (safe : Typed M σ c s.read) : Progress M σ c (tick M s) := by
  obtain ⟨z,reach,head⟩ := (tick_exact M s).path (σ := σ) .refl
  have good := (reach.preserve safe).progress
  rw [head] at good
  cases eq : tick M s <;> rw [eq, Pulse.read] at good
  · exact good
  · refine ⟨good.1,good.2.1,?_,?_⟩
    · rw [Item.read, ← saved_eq]
      exact good.2.2.1
    · intro w hw
      rw [reply_empty]
      exact good.2.2.2 _ hw
  · exact good
  · exact good
  · exact good

/-- Dispatching through a higher-order value can change the expected
computation type. An argument may itself make requests or be a saved
resumption. The domain row controls which such requests are allowed. -/
inductive Uses (M : Machine n Key Atom) (σ : Interface n Key Atom)
    (initial : CoreComp n Key) (first : State n Key Atom) :
    CoreComp n Key → State n Key Atom → Prop where
  | initialState : Uses M σ initial first initial first
  | proceed {d a b} : Uses M σ initial first d a → Follows M σ a b →
      Uses M σ initial first d b
  | result {d u v x a l b r} : Uses M σ initial first d u → tick M u = .done v →
      Subtype Included d.1 (.arrow a l b r) → Typed M σ (a,l) x.read →
      Uses M σ initial first (b,r) ⟨call M v x, []⟩
  | payload {d u m v k x a l b r} : Uses M σ initial first d u → tick M u = .request m v k →
      Subtype Included (σ.input m.key) (.arrow a l b r) → Typed M σ (a,l) x.read →
      Uses M σ initial first (b,r) ⟨call M v x, []⟩
  | resume {d u m v k x} : Uses M σ initial first d u → tick M u = .request m v k →
      Typed M σ (σ.output m.key, emptyRow) x.read →
      Uses M σ initial first d ⟨call M (.resume k) x, []⟩

theorem callable {ty a b : CoreType n Key} {v : Item n Key Atom} {x : Work n Key Atom}
    {l r : RecursiveRows.SetRow n Key}
    (fn : Has M σ ty v.read) (sub : Subtype Included ty (.arrow a l b r))
    (arg : Typed M σ (a,l) x.read) : Typed M σ (b,r) (call M v x).read := by
  rw [call_eq]
  exact Has.call (fun j => (fn j).widen sub) arg

theorem Uses.preserve {d : CoreComp n Key} (path : Uses M σ c s d t)
    (safe : Typed M σ c s.read) : Typed M σ d t.read := by
  induction path with
  | initialState => exact safe
  | proceed _ steps ih => exact steps.project.preserve ih
  | result _ head sub arg ih =>
    have ok := progress ih
    rw [head, Progress] at ok
    rw [read_fresh]
    exact callable ok sub arg
  | payload _ head sub arg ih =>
    have ok := progress ih
    rw [head, Progress] at ok
    rw [read_fresh]
    exact callable ok.2.1 sub arg
  | resume _ head arg ih =>
    have ok := progress ih
    rw [head, Progress] at ok
    rw [read_fresh, call_eq]
    exact Has.call ok.2.2.1 arg

structure SafeState (M : Machine n Key Atom) (σ : Interface n Key Atom)
    (c : CoreComp n Key) (s : State n Key Atom) : Prop where
  typed : Typed M σ c s.read
  head : Progress M σ c (tick M s)
  future : ∀ d t, Uses M σ c s d t → Typed M σ d t.read ∧ Progress M σ d (tick M t)

theorem safety (safe : Typed M σ c s.read) : SafeState M σ c s :=
  ⟨safe,progress safe,fun _ _ path => ⟨path.preserve safe,progress (path.preserve safe)⟩⟩

theorem SafeState.no_error (safe : SafeState M σ c s) : tick M s ≠ .error := by
  intro bad
  have ok := safe.head
  rw [bad, Progress] at ok
  exact ok

theorem SafeState.preserve (safe : SafeState M σ c s) (path : Follows M σ s t) :
    SafeState M σ c t := safety (path.project.preserve safe.typed)

end Yulang.UnifiedInference.ArrowPackets.Windows
