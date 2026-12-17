import Yulang.AdaptiveUnfolding

/-! Unique observations without a common recursion bound.

An observer sees atomic data, pair structure and the presence of a
function. It can apply functions, but cannot inspect their implementation.
At each node a different bound is allowed. The observer can answer the
same request differently on any number of branches. The existence proof
by cases on eventual observation is not a termination test.
-/
namespace Yulang.UnifiedInference.RecursiveExecution.Limit

open Directed (Occurrence)
open OperationalTyping (Shape)
open PartialEvaluation (Trace Val Result done stop Member Good)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationPackets (Interface Fits)

variable {n : Nat} {Key Atom : Type} {s : Shape}
  {σ : Interface n Key Atom} {c : CoreComp n Key}
  {seq : Nat → Result n Key Atom s}

/-- The public data of a value. Functions are tested through application,
not by equality of host closures. -/
def Data (Atom : Type) : Shape → Type
  | .atom => Atom
  | .pair a b => Data Atom a × Data Atom b
  | .arrow _ _ => Unit

def read : (s : Shape) → Val n Key Atom s → Data Atom s
  | .atom, x => x
  | .pair a b, x => (read a x.1, read b x.2)
  | .arrow _ _, _ => ()

theorem read_eq {x y : Val n Key Atom s} (e : ExtVal s x y) :
    read s x = read s y := by
  induction s with
  | atom => exact e
  | pair a b l r => exact Prod.ext (l e.1) (r e.2)
  | arrow => rfl

inductive Event (n : Nat) (Key Atom : Type) (s : Shape)
  | result (data : Data Atom s)
  | request (mark : Occurrence n Key) (payload : Atom)

def event : Result n Key Atom s → Option (Event n Key Atom s)
  | .pure none => none
  | .pure (some x) => some (.result (read s x))
  | .request m v _ => some (.request m v)

/-- No event means every approximation cuts at this node. A visible
event at any approximation must persist at every larger bound. -/
def Shows (seq : Nat → Result n Key Atom s) : Option (Event n Key Atom s) → Prop
  | none => ∀ k, seq k = stop
  | some e => ∃ k, event (seq k) = some e

def Settled (seq : Nat → Result n Key Atom s) (e : Option (Event n Key Atom s)) :=
  ∃ k, ∀ j ≥ k, event (seq j) = e

theorem later (mono : Increasing (ExtVal s) seq) {k j : Nat} {e}
    (seen : event (seq k) = some e) (le : k ≤ j) : event (seq j) = some e := by
  have h := mono le
  generalize seq k = a at seen h
  generalize seq j = b at h ⊢
  cases h with
  | cut => cases seen
  | request => exact seen
  | value rel => simpa only [event, done, read_eq rel] using seen

theorem settles (mono : Increasing (ExtVal s) seq) {e} :
    Shows seq e ↔ Settled seq e := by
  cases e with
  | some e =>
    exact ⟨fun ⟨k, h⟩ => ⟨k, fun _ => later mono h⟩,
      fun ⟨k, h⟩ => ⟨k, h k (Nat.le_refl _)⟩⟩
  | none =>
    constructor
    · exact fun h => ⟨0, fun j _ => by rw [h j]; rfl⟩
    · rintro ⟨k, h⟩ i
      have gap : event (seq i) = none := by
        cases hit : event (seq i) with
        | none => rfl
        | some e =>
          have bad := later mono hit (Nat.le_max_right k i)
          rw [h _ (Nat.le_max_left k i)] at bad
          cases bad
      cases kind : seq i with
      | pure opt => cases opt <;> simp_all [event, stop]
      | request => rw [kind] at gap; cases gap

theorem unique (mono : Increasing (ExtVal s) seq) {a b} (x : Shows seq a) (y : Shows seq b) :
    a = b := by
  obtain ⟨i, u⟩ := (settles mono).mp x
  obtain ⟨j, v⟩ := (settles mono).mp y
  exact (u _ (Nat.le_max_left i j)).symm.trans (v _ (Nat.le_max_right i j))

theorem total (mono : Increasing (ExtVal s) seq) : ∃ e, Shows seq e ∧ ∀ f, Shows seq f → f = e := by
  by_cases silent : ∀ k, seq k = stop
  · exact ⟨none, silent, fun _ h => unique mono h silent⟩
  obtain ⟨i, visible⟩ := Classical.not_forall.mp silent
  have found : ∃ e, event (seq i) = some e := by
    cases kind : seq i with
    | pure value =>
      cases value with
      | none => exact (visible kind).elim
      | some => exact ⟨_, rfl⟩
    | request => exact ⟨_, rfl⟩
  obtain ⟨e, hit⟩ := found
  exact ⟨some e, ⟨i, hit⟩, fun _ h => unique mono h (show Shows seq (some e) from ⟨i, hit⟩)⟩

def answer (seq : Nat → Result n Key Atom s) (v : Atom) :=
  fun k => follow [v] (seq k)

/-- One observation for *every* admissible response, with no single
fuel parameter for the resulting tree. `Member` tests every functional
result on arbitrary arguments meeting its domain. -/
def Safe (σ : Interface n Key Atom) (c : CoreComp n Key) :
    Nat → (Nat → Result n Key Atom s) → Prop
  | 0, _ => True
  | d+1, seq =>
    (∃ e, Shows seq e ∧ ∀ f, Shows seq f → f = e) ∧
    (∀ k v, seq k = done v → Member σ c.1 s v) ∧
    ∀ m v, Shows seq (some (.request m v)) →
      c.2 m ∧ Fits (σ.input m.key) (σ.describe v) ∧
        ∀ z, Fits (σ.output m.key) (σ.describe z) → Safe σ c d (answer seq z)

theorem safe (mono : Increasing (ExtVal s) seq) (ok : ∀ d k, Prefix σ c d (seq k)) (d : Nat) :
    Safe σ c d seq := by
  induction d generalizing seq with
  | zero => trivial
  | succ d ih =>
    refine ⟨total mono, fun k v hit => ?_, ?_⟩
    · have member := ok 1 k
      rw [hit] at member
      exact member
    · rintro m v ⟨k, hit⟩
      have first := ok 1 k
      cases he : seq k with
      | pure val => rw [he] at hit; cases val <;> cases hit
      | request mark payload f =>
        rw [he] at hit first
        cases hit
        refine ⟨first.1, first.2.1, fun z hz => ih (mono.follow [z]) ?_⟩
        intro depth j
        have here := ok (depth + 1) j
        have related := mono (Nat.le_max_left j k)
        have old := later mono (e := .request m v) (k := k)
          (by rw [he]; rfl) (Nat.le_max_right j k)
        change Prefix σ c depth (follow [z] (seq j))
        generalize seq j = x at here related ⊢
        generalize seq (max j k) = y at old related
        cases related with
        | cut => exact show Prefix _ _ _ stop from by cases depth <;> trivial
        | value => cases old
        | request =>
          cases old
          exact here.2.2 z hz

/-- Prefixes of arbitrary observation depth characterize the whole
finite approximation, not just its first dispatch. -/
theorem good_of_all {t : Result n Key Atom s} (all : ∀ d, Prefix σ c d t) :
    Good σ c t := by
  induction t with
  | pure opt => cases opt <;> exact all 1
  | request m payload next ih =>
    exact ⟨(all 1).1, (all 1).2.1, fun v hv => ih v fun d => (all (d+1)).2.2 v hv⟩

/-- This implication holds even for open environments that are not
self-related. No agreement between different approximations is needed. -/
theorem observed {answers t} (all : ∀ d k, Prefix σ c d (seq k))
    (h : Observed σ seq answers t) : Good σ c t := by
  obtain ⟨k, typed, rfl⟩ := h
  exact valid_follow answers (good_of_all fun d => all d k) typed

structure Behavior (σ : Interface n Key Atom) (c : CoreComp n Key)
    (seq : Nat → Result n Key Atom s) : Prop where
  increasing : Increasing (ExtVal s) seq
  every : ∀ k, Good σ c (seq k)

theorem Behavior.safe (h : Behavior σ c seq) (d : Nat) : Safe σ c d seq :=
  Limit.safe h.increasing (fun depth k => prefix_of_valid c depth _ (h.every k)) d

theorem Behavior.adaptive (h : Behavior σ c seq) {start log last t}
    (record : Adaptive seq start log last t) (perm : Permitted σ log) :
    Good σ c t := by
  exact observed (answers := log.map Exchange.reply ++ [])
    (fun d k => prefix_of_valid c d _ (h.every k))
    ((observed_iff_adaptive h.increasing).mpr
      ⟨log, [], last, rfl, (record.replay h.increasing).2.adaptive (Nat.zero_le _), perm, Or.inl rfl⟩)

open PartialEvaluation (Meets thenDo)
open InfiniteRowHygiene (joinRow)

variable {a b : Shape} {x y : CoreComp n Key} {r : RecursiveRows.SetRow n Key}
  {f : Nat → Result n Key Atom (.arrow a b)} {arg : Nat → Result n Key Atom a}

/-- Even when the observable value has functional components, the
caller can test it by application at arbitrary observation depths.
Argument effects enter through the arrow's domain, not at construction. -/
theorem Behavior.apply
    (function : Behavior σ (.arrow x.1 x.2 y.1 y.2, r) f)
    (argument : Behavior σ x arg) :
    Behavior σ (y.1, joinRow r y.2) (fun k => thenDo (f k) (fun g => g (arg k))) := by
  refine ⟨fun i j le => (function.increasing le).bind _ _ ?_, fun i => ?_⟩
  · exact fun _ _ fg => fg _ _ (argument.increasing le)
  · exact (function.every i).bind fun _ g => g _ (argument.every i)

end Yulang.UnifiedInference.RecursiveExecution.Limit
