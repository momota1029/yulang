import Yulang.ProviderLink
import Yulang.AdaptiveUnfolding

/-! A finite dialogue with checked closed programs.
A responder is an ordinary typed closure from the operation argument
to its reply. Each actual reply is computed from the observed payload.
Responders may diverge. Exporting a value requires actual replies
along the observed path. Their types follow from the two programs.

After a successful dialogue the returned value can itself become a
pure input to an open client, including a returned function. Only the
first-order replies must remain literally equal at larger bounds. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets

open OperationalTyping (Env Shape)
open FieldInference (Layout)
open PartialEvaluation (Val Result done thenDo Good Member)
open RecursiveExecution (Ctx ExtEnv ExtVal Extends Exchange Replay Admissible Permitted)
open OperationPackets (Fits)
open Inference (Base TyTerm)
open InfiniteOperationalCorrespondence (CoreComp Model)
open InfiniteRowHygiene (emptyRow)
open DictionaryParameters (Assignment Decls ValidDecls assign)

variable {n : Nat} {Key Leaf α : Type}
  {sig : Signature Key α} {tag : Leaf → Base}
  {δ : Decls n Key (Data Leaf)} {σ : Assignment n Key α}
  {op : Key} {k m : Nat} {d reply : Data Leaf}

private def changeLayout {s t : Layout} (same : s = t) (v : Result n Key (Data Leaf) s.shape) :
    Result n Key (Data Leaf) t.shape := same ▸ v

private theorem change_good {s t : Layout} (same : s = t)
    {x : Result n Key (Data Leaf) s.shape}
    {p : OperationPackets.Interface n Key (Data Leaf)} {c : CoreComp n Key}
    (ok : Good p (s := s.shape) c x) : Good p (s := t.shape) c (changeLayout same x) := by
  cases same
  exact ok

private theorem change_mono {s t : Layout} (same : s = t)
    {x y : Result n Key (Data Leaf) s.shape} (h : Extends (ExtVal s.shape) x y) :
    Extends (ExtVal t.shape) (changeLayout same x) (changeLayout same y) := by
  cases same
  exact h

variable [DecidableEq Key]

structure Responder (δ : Decls n Key (Data Leaf)) (sig : Signature Key α)
    (tag : Leaf → Base) (σ : Assignment n Key α) (op : Key) where
  keys : List Key
  src : Source n Key (Data Leaf)
  out : Artifact δ (layouts sig keys []) α
  checked : compile sig keys tag δ [] [] src = some out
  shape : out.client.layout = .arrow (layout (sig.argument op)) (layout (sig.reply op))
  typed : Instance δ (scheme δ (layouts sig keys []) out) σ
    (.arrow (meaning σ.outer (sig.argument op)) emptyRow
      (meaning σ.outer (sig.reply op)) emptyRow,emptyRow)

namespace Responder

variable (r : Responder δ sig tag σ op)

def call (k : Nat) (payload : Data Leaf) :
    Option (Result n Key (Data Leaf) (layout (sig.reply op)).shape) := do
  let arg ← unpack (n := n) (Key := Key) (sig.argument op) payload
  let code ← execute sig r.keys δ [] r.out σ Env.nil k
  return thenDo (changeLayout r.shape code) fun f => f (done arg)

/-- The request may diverge in the closed responder. Even so, a valid
argument cannot lead to bad decoding or failure of dictionary linking. -/
theorem call_valid (valid : ValidDecls δ)
    (input : Fits (meaning σ.outer (sig.argument op)) (describe tag d)) (k : Nat) :
    ∃ t, r.call k d = some t ∧ Good ((protocol tag sig).eval σ.outer)
      (s := (layout (sig.reply op)).shape) (meaning σ.outer (sig.reply op),emptyRow) t := by
  obtain ⟨arg,decoded,argument,_⟩ :=
    unpack_valid tag sig σ.outer (sig.argument op) d input
  obtain ⟨code,ran,good⟩ := execute_good (env := Env.nil) valid r.checked r.typed
    ⟨[],RecursiveEffects.EnvRel.nil _ _ _ _,fun i => nomatch i⟩ k
  have closure := change_good r.shape good
  simp only [call,decoded,ran,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,exists_eq_left']
  obtain ⟨o,found⟩ := PartialEvaluation.Meets.pure closure
  rw [found] at closure ⊢
  cases o with
  | none => trivial
  | some f => exact closure _ argument

theorem call_mono (le : k ≤ m) (d : Data Leaf) :
    Option.Rel (Extends (ExtVal (layout (sig.reply op)).shape))
      (r.call k d) (r.call m d) := by
  have ext := closed_mono (σ := σ) r.checked le
  unfold call
  cases unpack (n := n) (Key := Key) (sig.argument op) d with
  | none => exact .none
  | some arg =>
    generalize execute sig r.keys δ [] r.out σ Env.nil k = x,
      execute sig r.keys δ [] r.out σ Env.nil m = y at ext ⊢
    cases ext with
    | none => exact .none
    | some h =>
      apply Option.Rel.some
      apply (change_mono r.shape h).bind
      intro _ _ uses
      exact uses _ _ (.value ((extValue_iff _ arg arg).mpr rfl))

/-- Evidence of an actual reply, containing no typing assumption on
either the payload or reply. -/
def Sent (k : Nat) (d reply : Data Leaf) :=
  ∃ v, r.call k d = some (done v) ∧ pack (sig.reply op) v = reply

variable {r}

theorem Sent.fits (h : r.Sent k d reply) (valid : ValidDecls δ)
    (input : Fits (meaning σ.outer (sig.argument op)) (describe tag d)) :
    Fits (meaning σ.outer (sig.reply op)) (describe tag reply) := by
  obtain ⟨t,ran,good⟩ := r.call_valid valid input k
  obtain ⟨v,eq,rfl⟩ := h
  cases Option.some.inj (ran.symm.trans eq)
  exact pack_valid tag sig σ.outer _ _ good

theorem Sent.later (h : r.Sent k d reply) (le : k ≤ m) : r.Sent m d reply := by
  obtain ⟨v,ran,rfl⟩ := h
  have more := r.call_mono le d
  rw [ran] at more
  unfold Sent
  generalize r.call m d = larger at more ⊢
  cases more with
  | some step =>
    cases step with
    | value rel =>
      cases (extValue_iff _ _ _).mp rel
      exact ⟨_,rfl,rfl⟩

end Responder

/-- The program producing a reply may be chosen separately for each
exchange, even for repeated invocations of the same operation. -/
inductive Replies (δ : Decls n Key (Data Leaf)) (sig : Signature Key α)
    (tag : Leaf → Base) (σ : Assignment n Key α) :
    List (Exchange n Key (Data Leaf)) → Type 1 where
  | nil : Replies δ sig tag σ []
  | cons {e : Exchange n Key (Data Leaf)} :
      Responder δ sig tag σ e.mark.key → Replies δ sig tag σ rest →
      Replies δ sig tag σ (e :: rest)

variable {log : List (Exchange n Key (Data Leaf))}
  {replies : Replies δ sig tag σ log} {c : CoreComp n Key} {s : Shape}

namespace Replies

def Ran (k : Nat) {log} : Replies δ sig tag σ log → Prop
  | .nil => True
  | .cons (e := e) r rest => r.Sent k e.payload e.reply ∧ rest.Ran k

/-- The witnesses need not initially agree on a bound. -/
def Returned {log} : Replies δ sig tag σ log → Prop
  | .nil => True
  | .cons (e := e) r rest => (∃ k, r.Sent k e.payload e.reply) ∧ rest.Returned

theorem Returned.uniform (ran : replies.Returned) :
    ∃ bound, ∀ k, bound ≤ k → replies.Ran k := by
  induction replies with
  | nil => exact ⟨0,fun _ _ => True.intro⟩
  | cons r tail ih =>
    obtain ⟨k,answered⟩ := ran.1
    obtain ⟨bound,later⟩ := ih ran.2
    exact ⟨max k bound,fun _ le =>
      ⟨answered.later (Nat.le_trans (Nat.le_max_left _ _) le),
        later _ (Nat.le_trans (Nat.le_max_right _ _) le)⟩⟩

theorem Ran.returned (ran : replies.Ran k) : replies.Returned := by
  induction replies with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨k,ran.1⟩,ih ran.2⟩

variable {t u : Result n Key (Data Leaf) s}

/-- The client validates the closed responder's input. In turn its
execution validates exactly the answer used by the client. -/
theorem Returned.permitted (ran : replies.Returned) (valid : ValidDecls δ)
    (good : Good ((protocol tag sig).eval σ.outer) c t) (seen : Replay t log u) :
    Permitted ((protocol tag sig).eval σ.outer) log := by
  induction replies generalizing t with
  | nil => exact fun _ h => nomatch h
  | @cons rest e r tail ih =>
    cases seen with
    | step later =>
      obtain ⟨_,first⟩ := ran.1
      have fits := first.fits valid good.2.1
      have remaining := ih ran.2 (good.2.2 e.reply fits) later
      intro a h
      rcases List.mem_cons.mp h with rfl | m
      · exact fits
      · exact remaining a m

theorem Returned.admissible (ran : replies.Returned) (valid : ValidDecls δ)
    (good : Good ((protocol tag sig).eval σ.outer) c t) (seen : Replay t log u) :
    Admissible ((protocol tag sig).eval σ.outer) (log.map Exchange.reply) t := by
  have projected := seen.project ((protocol tag sig).eval σ.outer) []
  rw [List.append_nil] at projected
  exact projected.2.mpr ⟨ran.permitted valid good seen,True.intro⟩

end Replies

omit [DecidableEq Key] in
private theorem replay_follow {t u : Result n Key (Data Leaf) s}
    (h : Replay t log u) : RecursiveExecution.follow (log.map Exchange.reply) t = u := by
  induction h with
  | done => rfl
  | step _ ih => exact ih

omit [DecidableEq Key] in
/-- Once a value is seen, later approximations have values at the same
path. A closure is compared on related arguments, not by equality. -/
private theorem replay_return {t u : Result n Key (Data Leaf) s}
    {v : Val n Key (Data Leaf) s}
    (seen : Replay t log (done v)) (larger : Extends (ExtVal s) t u) :
    ∃ w, Replay u log (done w) ∧ ExtVal s v w := by
  obtain ⟨_,later,more⟩ := seen.extend larger
  cases more with
  | value related => exact ⟨_,later,related⟩

def store (l : Layout) {Γ : List Layout} (env : Registers n Key Leaf Γ)
    (v : Val n Key (Data Leaf) l.shape) : Registers n Key Leaf (l :: Γ) :=
  Env.cons (s := l.shape) (done v) env

variable {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)}
  {keys : List Key} {out : Artifact δ (layouts sig keys Γ) α}
  {envs : Nat → Registers n Key Leaf Γ}
  {frames : Nat → Nat → Actual δ (layouts sig keys Γ) out}
  {sources : Providers δ sig tag Γ ctx} {slot : TyTerm (Nat ⊕ α)}

/-- Only the value is inserted into the new slot. The effects leading
to it have already been observed in the dialogue. -/
structure Exports (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Base) (σ : Assignment n Key α) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (out : Artifact δ (layouts sig keys Γ) α) (envs : Nat → Registers n Key Leaf Γ)
    (frames : Nat → Nat → Actual δ (layouts sig keys Γ) out) (slot : TyTerm (Nat ⊕ α))
    (log : List (Exchange n Key (Data Leaf))) (i j : Nat)
    (values : Nat → Nat → Val n Key (Data Leaf) out.client.layout.shape) : Prop where
  returned : ∀ a b, Replay (RecursiveExecution.run (j+b) (frames (i+a) (j+b)) out.client.code)
    log (done (values a b))
  admissible : ∀ a b, Admissible ((protocol tag sig).eval σ.outer)
    (log.map Exchange.reply) (RecursiveExecution.run (j+b) (frames (i+a) (j+b)) out.client.code)
  inputs : ∀ a b, EnvRel δ (protocol tag sig) (out.client.layout :: Γ)
    (.mono (.pure slot) :: ctx) σ (store out.client.layout (envs (i+a)) (values a b))
  extendsAt : ∀ ⦃a b x y⦄, a ≤ x → b ≤ y →
    ExtEnv (store out.client.layout (envs (i+a)) (values a b))
      (store out.client.layout (envs (i+x)) (values x y))

private def terminal : Result n Key (Data Leaf) s → Option (Val n Key (Data Leaf) s)
  | .pure v => v
  | .request .. => none

/-- A checked source, an actual history of its requests and a closed
producer for each consumed reply suffice. Reply types and monotonicity
of the imported value at all larger bounds are conclusions. -/
theorem Linked.export_value
    (link : Linked sig keys tag δ Γ ctx out σ c envs frames)
    (generated : sources.Provides σ envs) (valid : ValidDecls δ)
    (declared : slot.eval (Model n Key) (assign δ σ σ.nominal ∘ Sum.inr) = c.1)
    {i j : Nat} {v : Val n Key (Data Leaf) out.client.layout.shape}
    (seen : Replay (RecursiveExecution.run j (frames i j) out.client.code) log (done v))
    (sent : replies.Returned) :
    (∃ bound, ∀ k, bound ≤ k → replies.Ran k) ∧
    ∃ values : Nat → Nat → Val n Key (Data Leaf) out.client.layout.shape,
      values 0 0 = v ∧ Exports δ sig keys tag σ Γ ctx out envs frames slot log i j values := by
  let runAt (a b : Nat) := RecursiveExecution.run (j+b) (frames (i+a) (j+b)) out.client.code
  let result (a b : Nat) :=
    terminal (s := out.client.layout.shape) (RecursiveExecution.follow (log.map Exchange.reply)
      (runAt a b))
  have later (a b : Nat) : ∃ w, Replay (runAt a b) log (done w) ∧
      ExtVal out.client.layout.shape v w :=
    replay_return seen (link.run_mono (Nat.le_add_right i a) (Nat.le_add_right j b))
  have present (a b : Nat) : (result a b).isSome = true := by
    obtain ⟨w,recorded,_⟩ := later a b
    unfold result
    rw [replay_follow recorded]
    rfl
  let values (a b : Nat) := (result a b).get (present a b)
  have unique (a b : Nat) {w} (recorded : Replay (runAt a b) log (done w)) :
      values a b = w := by
    apply Option.some.inj
    exact (Option.some_get (present a b)).trans
      (congrArg (terminal (s := out.client.layout.shape)) (replay_follow recorded))
  have recorded (a b : Nat) : Replay (runAt a b) log (done (values a b)) := by
    obtain ⟨w,actual,_⟩ := later a b
    rw [unique a b actual]
    exact actual
  have repliesOk (a b : Nat) :=
    sent.admissible valid (link.good (i+a) (j+b)) (recorded a b)
  refine ⟨sent.uniform,values,unique 0 0 seen,recorded,repliesOk,?_,?_⟩
  · intro a b
    have typed := RecursiveExecution.valid_follow _ (link.good (i+a) (j+b)) (repliesOk a b)
    rw [replay_follow (recorded a b)] at typed
    obtain ⟨_,related,inputs⟩ := generated.inputs (i+a)
    refine ⟨_,related.mono (.pure slot),inputs.mono _ _ ?_⟩
    apply PartialEvaluation.returned
    change Member _ (slot.eval (Model n Key) (assign δ σ σ.nominal ∘ Sum.inr))
      out.client.layout.shape (values a b)
    rw [declared]
    exact typed
  · intro a b x y first second
    have bigger := link.run_mono (Nat.add_le_add_left first i) (Nat.add_le_add_left second j)
    obtain ⟨w,actual,extended⟩ := replay_return (recorded a b) bigger
    rw [unique x y actual]
    intro s pos
    exact ExtEnv.cons (generated.extendsAt (Nat.add_le_add_left first i)) (.value extended) pos

/-- Execute an independently compiled consumer on the exported value.
The provider, the expression performing the dialogue, and the consumer
can all grow at different rates. The client receives no assumptions
about the external slot beyond those proved by the export. -/
theorem Exports.consume
    {values i j}
    (cert : Exports δ sig keys tag σ Γ ctx out envs frames slot log i j values)
    {more : List Key} {src : Source n Key (Data Leaf)}
    {client : Artifact δ (layouts sig more (out.client.layout :: Γ)) α}
    (valid : ValidDecls δ)
    (ok : compile sig more tag δ (out.client.layout :: Γ) (.mono (.pure slot) :: ctx)
      src = some client)
    (typed : Instance δ (scheme δ (layouts sig more (out.client.layout :: Γ)) client) σ c) :
    ∃ trace : Nat → Nat → Nat → Result n Key (Data Leaf) client.client.layout.shape,
      (∀ a b k extra, shared sig more δ (out.client.layout :: Γ) client σ
        (store out.client.layout (envs (i+a)) (values a b)) extra k = some (trace a b k)) ∧
      (∀ a b k, Good ((protocol tag sig).eval σ.outer)
        (s := client.client.layout.shape) c (trace a b k)) ∧
      ∀ ⦃a b k x y m⦄, a ≤ x → b ≤ y → k ≤ m →
        Extends (ExtVal client.client.layout.shape) (trace a b k) (trace x y m) := by
  let runAt (a b k : Nat) := execute sig more δ (out.client.layout :: Γ) client σ
    (store out.client.layout (envs (i+a)) (values a b)) k
  have present (a b k : Nat) : (runAt a b k).isSome = true := by
    obtain ⟨_,ran,_⟩ := execute_good valid ok typed (cert.inputs a b) k
    exact Option.isSome_of_eq_some ran
  let trace (a b k : Nat) := (runAt a b k).get (present a b k)
  have ran (a b k : Nat) : runAt a b k = some (trace a b k) :=
    Option.eq_some_of_isSome (present a b k)
  refine ⟨trace,?_,?_,?_⟩
  · intro a b k extra
    rw [shared_eq]
    exact ran a b k
  · intro a b k
    obtain ⟨_,actual,h⟩ := execute_good valid ok typed (cert.inputs a b) k
    cases Option.some.inj (actual.symm.trans (ran a b k))
    exact h
  · intro a b k x y m first second third
    have ext : Option.Rel (Extends (ExtVal client.client.layout.shape))
        (runAt a b k) (runAt x y m) := execute_mono ok third (cert.extendsAt first second)
    rw [ran,ran,Option.rel_some_some] at ext
    exact ext

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
