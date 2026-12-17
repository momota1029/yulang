import Yulang.UnfoldingOrder

/-! Finite observations with a different unfolding bound at every
request. A history records each signed occurrence and payload as well
as the actual reply. The observer can raise the bound before inspecting
the next node. All previously consumed replies then lead to the same
requests, and the last bound suffices to replay the entire history. -/
namespace Yulang.UnifiedInference.RecursiveExecution

open Directed (Occurrence)
open PartialEvaluation (Trace Result)
open OperationalTyping (Shape)
open OperationPackets (Interface Fits)

variable {n : Nat} {Key Atom A : Type} {p : A → A → Prop}

structure Exchange (n : Nat) (Key Atom : Type) where
  mark : Occurrence n Key
  payload : Atom
  reply : Atom

/-- Every reply in the history must be consumed by a real request. -/
inductive Replay : Trace n Key Atom A → List (Exchange n Key Atom) →
    Trace n Key Atom A → Prop where
  | done : Replay t [] t
  | step {e : Exchange n Key Atom} {cont : Atom → Trace n Key Atom A} :
      Replay (cont e.reply) rest t → Replay (.request e.mark e.payload cont) (e :: rest) t

/-- Increase the bound as needed. For future observations, only the
reply is fixed. In particular a continuation observed at the old
bound is never assumed to be identical at the new bound. -/
inductive Adaptive : (Nat → Trace n Key Atom A) → Nat → List (Exchange n Key Atom) →
    Nat → Trace n Key Atom A → Prop where
  | done {seq : Nat → Trace n Key Atom A} :
      start ≤ last → Adaptive seq start [] last (seq last)
  | step {seq : Nat → Trace n Key Atom A} {e : Exchange n Key Atom} :
      start ≤ k → seq k = .request e.mark e.payload cont →
      Adaptive (fun j => follow [e.reply] (seq j)) k rest last t →
      Adaptive seq start (e :: rest) last t

variable {seq : Nat → Trace n Key Atom A} {start last : Nat}
  {s t u : Trace n Key Atom A} {log : List (Exchange n Key Atom)}

def Increasing (p : A → A → Prop) (seq : Nat → Trace n Key Atom A) :=
  ∀ ⦃k m⦄, k ≤ m → Extends p (seq k) (seq m)

theorem Increasing.follow (mono : Increasing p seq) (answers : List Atom) :
    Increasing p (fun j => RecursiveExecution.follow answers (seq j)) :=
  fun _ _ le => (mono le).follow answers

theorem Replay.extend (h : Replay s log t) (larger : Extends p s u) :
    ∃ v, Replay u log v ∧ Extends p t v := by
  induction h generalizing u with
  | done => exact ⟨_, .done, larger⟩
  | @step _ _ e _ _ ih =>
    cases larger with
    | request resumes =>
      obtain ⟨_, seen, ext⟩ := ih (resumes e.reply)
      exact ⟨_, .step seen, ext⟩

theorem Adaptive.replay (h : Adaptive seq start log last t) (mono : Increasing p seq) :
    start ≤ last ∧ Replay (seq last) log t := by
  induction h with
  | done le => exact ⟨le, .done⟩
  | @step start k cont rest last t seq e le seen _ ih =>
    obtain ⟨upto, replay⟩ := ih (mono.follow [e.reply])
    have more := mono upto
    rw [seen] at more
    refine ⟨Nat.le_trans le upto, ?_⟩
    change Replay (follow [e.reply] (seq last)) rest t at replay
    generalize seq last = tree at replay more ⊢
    cases more with
    | request => exact .step replay

theorem Replay.adaptive (h : Replay (seq last) log t) (le : start ≤ last) :
    Adaptive seq start log last t := by
  induction log generalizing seq start with
  | nil =>
    have eq : seq last = t := by
      generalize seq last = tree at h ⊢
      cases h
      rfl
    rw [← eq]
    exact .done le
  | cons e rest ih =>
    generalize seen : seq last = tree at h
    cases h with
    | step after =>
      refine .step le seen (ih ?_ (Nat.le_refl _))
      rw [seen]
      exact after

theorem adaptive_iff (mono : Increasing p seq) :
    Adaptive seq start log last t ↔ start ≤ last ∧ Replay (seq last) log t :=
  ⟨fun h => h.replay mono, fun h => h.2.adaptive h.1⟩

variable {σ : Interface n Key Atom} {answers : List Atom}

/-- Only replies that were actually consumed require evidence. -/
def Permitted (σ : Interface n Key Atom) (log : List (Exchange n Key Atom)) :=
  ∀ e ∈ log, Fits (σ.output e.mark.key) (σ.describe e.reply)

theorem Replay.project (h : Replay s log t) (σ : Interface n Key Atom) (unused : List Atom) :
    follow (log.map Exchange.reply ++ unused) s = follow unused t ∧
      (Admissible σ (log.map Exchange.reply ++ unused) s ↔
        Permitted σ log ∧ Admissible σ unused t) := by
  induction h with
  | done => simp [Permitted]
  | @step rest t e cont h ih =>
    simp only [List.map_cons, List.cons_append, follow, Admissible]
    exact ⟨ih.1, by rw [ih.2]; simp [Permitted, and_assoc]⟩

/-- `follow` ignores the remainder once it reaches a cut or return.
Preserve that convention without allowing replies to invented requests. -/
def Remainder (unused : List Atom) (t : Trace n Key Atom A) :=
  unused = [] ∨ ∃ v, t = .pure v

theorem replay_follow (answers : List Atom) (s : Trace n Key Atom A) :
    ∃ log unused, answers = log.map Exchange.reply ++ unused ∧
      Replay s log (follow answers s) ∧ Remainder unused (follow answers s) := by
  induction answers generalizing s with
  | nil => exact ⟨[],[],rfl,.done,.inl rfl⟩
  | cons a as ih =>
    cases s with
    | pure v => exact ⟨[],a :: as,rfl,.done,.inr ⟨v,rfl⟩⟩
    | request mark payload cont =>
      obtain ⟨log,unused,eq,seen,rest⟩ := ih (cont a)
      exact ⟨⟨mark,payload,a⟩ :: log, unused, congrArg (List.cons a) eq,
        .step (e := ⟨mark,payload,a⟩) seen, rest⟩

theorem admissible_follow_iff :
    Admissible σ answers s ∧ follow answers s = t ↔
      ∃ log unused, answers = log.map Exchange.reply ++ unused ∧
        Replay s log t ∧ Permitted σ log ∧ Remainder unused t := by
  constructor
  · rintro ⟨ok,rfl⟩
    obtain ⟨log,unused,eq,seen,rest⟩ := replay_follow answers s
    rw [eq] at ok
    exact ⟨log, unused, eq, seen, (((seen.project σ unused).2).mp ok).1, rest⟩
  · rintro ⟨log,unused,rfl,seen,ok,rest⟩
    rw [(seen.project σ unused).1, (seen.project σ unused).2]
    refine ⟨⟨ok,?_⟩,?_⟩ <;> rcases rest with rfl | ⟨v,rfl⟩
    · exact True.intro
    · cases unused <;> exact True.intro
    · rfl
    · cases unused <;> rfl

variable {shape : Shape}

/-- Equal observations, including the final continuation or function
itself. The last bound is existential and may depend on all replies. -/
theorem observed_iff_adaptive {seq : Nat → Result n Key Atom shape}
    {t : Result n Key Atom shape} {p : PartialEvaluation.Val n Key Atom shape →
      PartialEvaluation.Val n Key Atom shape → Prop} (mono : Increasing p seq) :
    Observed σ seq answers t ↔
      ∃ log unused last, answers = log.map Exchange.reply ++ unused ∧
        Adaptive seq 0 log last t ∧ Permitted σ log ∧ Remainder unused t := by
  constructor
  · rintro ⟨last,observed⟩
    obtain ⟨log,unused,eq,seen,allowed,rest⟩ := admissible_follow_iff.mp observed
    exact ⟨log,unused,last,eq,seen.adaptive (Nat.zero_le _),allowed,rest⟩
  · rintro ⟨log,unused,last,eq,seen,allowed,rest⟩
    exact ⟨last,admissible_follow_iff.mpr
      ⟨log,unused,eq,(seen.replay mono).2,allowed,rest⟩⟩

/-- Finitely many paths, including incompatible answers to the same
request, can be witnessed at once. Histories are preserved exactly.
At the shared bound a terminal cut can be filled and a returned
function can be extended. No common bound on an infinite set of paths
is needed. -/
theorem replay_together (mono : Increasing p seq)
    (paths : List (List (Exchange n Key Atom) × Trace n Key Atom A))
    (seen : ∀ x ∈ paths, ∃ last, Adaptive seq start x.1 last x.2) :
    ∃ bound, start ≤ bound ∧ ∀ j, bound ≤ j → ∀ x ∈ paths,
      ∃ v, Replay (seq j) x.1 v ∧ Extends p x.2 v := by
  induction paths with
  | nil => exact ⟨start,Nat.le_refl _,fun _ _ _ h => nomatch h⟩
  | cons y ys ih =>
    obtain ⟨last,recorded⟩ := seen y (.head _)
    obtain ⟨first,replay⟩ := recorded.replay mono
    obtain ⟨bound,_,later⟩ := ih (fun x h => seen x (.tail _ h))
    refine ⟨max last bound, Nat.le_trans first (Nat.le_max_left _ _), ?_⟩
    intro j le x h
    rcases List.mem_cons.mp h with rfl | other
    · exact replay.extend (mono (Nat.le_trans (Nat.le_max_left _ _) le))
    · exact later j (Nat.le_trans (Nat.le_max_right _ _) le) x other

end Yulang.UnifiedInference.RecursiveExecution
