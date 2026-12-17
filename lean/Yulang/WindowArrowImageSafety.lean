import Yulang.WindowArrowImageRuns
import Yulang.WindowArrowSafety

/-!
# All well-typed drives of the code image

`Follows` preserves the program's type across any number of driver
interruptions and supplied answers. `Uses` can additionally call a result,
payload or continuation, potentially changing the type of the next state.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image

open InfiniteOperationalCorrespondence (CoreComp)
open InfiniteRowHygiene (Included emptyRow)
open OperationPackets (Interface)
open StructuralBase (Subtype)

variable {n : Nat} {Key : Type} [DecidableEq Key]
    {R : Runtime n Key} {σ : Interface n Key Word}

inductive Follows (R : Runtime n Key) (σ : Interface n Key Word) :
    State n Key Word → State n Key Word → Prop where
  | refl : Follows R σ s s
  | step : Follows R σ s t → drive R m t = .step u → Follows R σ s u
  | answer : Follows R σ s t → drive R m t = .request occ d k →
      Has (machine R.lib) σ (σ.output occ.key) v.read → Follows R σ s (reply k v)

variable {s t : State n Key Word} {c : CoreComp n Key}

theorem Follows.project (path : Follows R σ s t) :
    Walk (machine R.lib) σ s.read t.read := by
  induction path with
  | refl => exact .refl
  | @step middle m _ _ head ih =>
    obtain ⟨z,reach,observed⟩ := (drive_exact R m middle).path ih
    rw [head, Pulse.read] at observed
    exact .step reach observed
  | @answer middle m _ _ _ _ _ head good ih =>
    obtain ⟨z,reach,observed⟩ := (drive_exact R m middle).path ih
    rw [head, Pulse.read] at observed
    rw [reply_empty]
    exact .answer reach observed good

theorem progress (safe : Typed (machine R.lib) σ c s.read) (m : Nat) :
    Progress (machine R.lib) σ c (drive R m s) := by
  obtain ⟨z,reach,head⟩ := (drive_exact R m s).path (σ := σ) .refl
  have ok := (reach.preserve safe).progress
  rw [head] at ok
  cases eq : drive R m s <;> rw [eq, Pulse.read] at ok
  · exact ok
  · refine ⟨ok.1,ok.2.1,?_,?_⟩
    · rw [Item.read, ← saved_eq]
      exact ok.2.2.1
    · intro w hw
      rw [reply_empty]
      exact ok.2.2.2 _ hw
  · exact ok
  · exact ok
  · exact ok

/-- Every legal feed is determined by the interface and the result type.
This does not assume that executing it will succeed. -/
inductive Legal (R : Runtime n Key) (σ : Interface n Key Word) (c : CoreComp n Key) :
    Pulse n Key Word → Feed n Key Word → CoreComp n Key → Prop where
  | answer : Has (machine R.lib) σ (σ.output occ.key) v.read →
      Legal R σ c (.request occ packet k) (.answer v) c
  | result : Subtype Included c.1 (.arrow a l b r) →
      Typed (machine R.lib) σ (a,l) x.read → Legal R σ c (.done v) (.callResult x) (b,r)
  | payload : Subtype Included (σ.input occ.key) (.arrow a l b r) →
      Typed (machine R.lib) σ (a,l) x.read →
      Legal R σ c (.request occ packet k) (.callPayload x) (b,r)
  | resume : Typed (machine R.lib) σ (σ.output occ.key, emptyRow) x.read →
      Legal R σ c (.request occ packet k) (.callResume x) c

theorem Legal.enabled {p : Pulse n Key Word} {f : Feed n Key Word} {d : CoreComp n Key}
    (ok : Legal R σ c p f d) (head : Progress (machine R.lib) σ c p) :
    ∃ u, feed R p f = some u ∧ Typed (machine R.lib) σ d u.read := by
  cases ok with
  | answer arg => exact ⟨_,rfl,head.2.2.2 _ arg⟩
  | result sub arg =>
    refine ⟨_,rfl,?_⟩
    rw [read_fresh,call_eq]
    exact Has.call (fun i => (head i).widen sub) arg
  | payload sub arg =>
    refine ⟨_,rfl,?_⟩
    rw [read_fresh,call_eq]
    exact Has.call (fun i => (head.2.1 i).widen sub) arg
  | resume arg =>
    refine ⟨_,rfl,?_⟩
    rw [read_fresh,call_eq]
    exact Has.call head.2.2.1 arg

inductive Uses (R : Runtime n Key) (σ : Interface n Key Word)
    (initial : CoreComp n Key) (first : State n Key Word) :
    CoreComp n Key → State n Key Word → Prop where
  | initialState : Uses R σ initial first initial first
  | proceed {a u v} : Uses R σ initial first a u → Follows R σ u v →
      Uses R σ initial first a v
  | feedAt {a b u v m f} : Uses R σ initial first a u →
      Legal R σ a (drive R m u) f b → feed R (drive R m u) f = some v →
      Uses R σ initial first b v

theorem Uses.preserve {d : CoreComp n Key} (path : Uses R σ c s d t)
    (safe : Typed (machine R.lib) σ c s.read) : Typed (machine R.lib) σ d t.read := by
  induction path with
  | initialState => exact safe
  | proceed _ steps ih => exact steps.project.preserve ih
  | feedAt _ ok hit ih =>
    obtain ⟨_,same,typed⟩ := ok.enabled (progress ih _)
    cases Option.some.inj (same.symm.trans hit)
    exact typed

structure SafeState (R : Runtime n Key) (σ : Interface n Key Word) (c : CoreComp n Key)
    (s : State n Key Word) : Prop where
  typed : Typed (machine R.lib) σ c s.read
  future : ∀ d t, Uses R σ c s d t →
    Typed (machine R.lib) σ d t.read ∧ ∀ m, Progress (machine R.lib) σ d (drive R m t)

theorem safety (safe : Typed (machine R.lib) σ c s.read) : SafeState R σ c s :=
  ⟨safe,fun _ _ path => ⟨path.preserve safe,progress (path.preserve safe)⟩⟩

theorem SafeState.no_error (safe : SafeState R σ c s) (m : Nat) : drive R m s ≠ .error := by
  intro failed
  have ok := progress (R := R) safe.typed m
  rw [failed, Progress] at ok
  exact ok

theorem SafeState.preserve (safe : SafeState R σ c s) (steps : Follows R σ s t) :
    SafeState R σ c t := safety (steps.project.preserve safe.typed)

theorem SafeState.response (safe : SafeState R σ c s) {m : Nat} {f : Feed n Key Word}
    {d : CoreComp n Key} (ok : Legal R σ c (drive R m s) f d) :
    ∃ u, feed R (drive R m s) f = some u ∧ SafeState R σ d u := by
  obtain ⟨u,hit,typed⟩ := ok.enabled (progress safe.typed m)
  exact ⟨u,hit,safety typed⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image
