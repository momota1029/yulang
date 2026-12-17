import Yulang.WindowByteLink

/-!
# The certified prefix guarantee for code fetched by address

Both predicates below run the bytecode interpreter directly. Semantic
typing of an exchanged value uses its ordinary object view. No safety
of a future step, answer, or handler selection is an input to `sound`.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

open Image (Word)
open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open DictionaryParameters (Assignment ValidDecls)
open Session (Client)

variable {n : Nat} {Key α : Type} [DecidableEq Key]

variable (R : Runtime n Key) (api : Interface n Key Word)

def Observed (c : CoreComp n Key) (h : Pulse n Key) : Prop :=
  h ≠ .error ∧
  (∀ a, h = .abort a → (∃ text, a = .str text) ∧ ∀ f, feed R h f = none) ∧
  (∀ v, h = .done v → Has (Image.machine R.tree.lib) api c.1 v.tree.read) ∧
  ∀ m d k, h = .request m d k →
    c.2 m ∧ Has (Image.machine R.tree.lib) api (api.input m.key) d.tree.read ∧
    Has (Image.machine R.tree.lib) api
      (.arrow (api.output m.key) InfiniteRowHygiene.emptyRow c.1 c.2) (Item.resume k).tree.read

theorem observed_iff (h : Pulse n Key) (c : CoreComp n Key) :
    Observed R api c h ↔ Certified.Observed R.tree api c h.tree := by
  cases h <;> simp [Observed, Certified.Observed, Pulse.tree, Item.tree, feed, Image.feed]

/-- Legal exchanges are defined by the original language types.
`intent_send` ensures that every exchange from the original theorem
is available to this machine. -/
def Legal (c : CoreComp n Key) (h : Pulse n Key) (f : Feed n Key) (d : CoreComp n Key) :=
  Image.Legal R.tree api c h.tree (intent f) d

def Prefix : Nat → CoreComp n Key → State n Key → Prop
  | 0, _, _ => True
  | depth+1, c, s => ∀ extra,
    let h := drive R extra s
    Observed R api c h ∧
    (∀ t, h = .step t → Prefix depth c t) ∧
    ∀ f d, Legal R api c h f d →
      ∃ t, feed R h f = some t ∧ Prefix depth d t

def SafePrefix (depth : Nat) (result : Option (State n Key))
    (a : CoreType n Key) (row : RecursiveRows.SetRow n Key) :=
  ∃ start, result = some start ∧ Prefix R api depth (a,row) start

omit [DecidableEq Key] in
theorem step_iff (h : Pulse n Key) (t : Windows.State n Key Word) :
    h.tree = .step t ↔ ∃ u, h = .step u ∧ u.tree = t := by
  cases h <;> simp [Pulse.tree]

theorem prefix_iff (depth : Nat) (c : CoreComp n Key) (s : State n Key) :
    Prefix R api depth c s ↔ Certified.Prefix R.tree api depth c s.tree := by
  induction depth generalizing s c with
  | zero => rfl
  | succ depth ih =>
    rw [Prefix,Certified.Prefix]
    apply forall_congr'
    intro extra
    rw [← drive_eq]
    generalize drive R extra s = h
    refine and_congr (observed_iff _ _ _ _) ?_
    constructor
    · rintro ⟨step,respond⟩
      constructor
      · intro t hit
        obtain ⟨u,next,rfl⟩ := (step_iff h t).mp hit
        exact (ih c u).mp (step u next)
      · intro f d legal
        have sent : Legal R api c h (send f) d := by rwa [Legal,intent_send]
        obtain ⟨t,hit,good⟩ := respond _ _ sent
        refine ⟨t.tree,?_,(ih d t).mp good⟩
        have eq := feed_eq R h (send f)
        rw [hit,intent_send] at eq
        exact eq.symm
    · rintro ⟨step,respond⟩
      constructor
      · intro t hit
        exact (ih c t).mpr (step t.tree ((step_iff h t.tree).mpr ⟨t,hit,rfl⟩))
      · intro f d legal
        obtain ⟨t,hit,good⟩ := respond (intent f) d legal
        rw [← feed_eq] at hit
        obtain ⟨u,next,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨u,next,(ih d u).mpr good⟩

theorem safe_iff (depth : Nat) (result : Option (State n Key))
    (a : CoreType n Key) (row : RecursiveRows.SetRow n Key) :
    SafePrefix R api depth result a row ↔
      Certified.SafePrefix R.tree api depth (result.map State.tree) a row := by
  cases result <;> simp [SafePrefix,Certified.SafePrefix,prefix_iff]

variable {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : Assignment n Key α} {env : Certified.Env n Key}
    {c : CoreComp n Key} {I : Certified.Output n Key α}
    {left right : List (Client n Key Word α)} {cut : Nat}

def run (Δ : Certified.Declarations n Key α) (code : Code n Key)
    (σ : Assignment n Key α) (env : Certified.Env n Key) :=
  link Δ.dictionaries σ code (inputs env)

omit [DecidableEq Key] in
theorem run_eq (code : Certified.Code n Key) :
    (run Δ (lower Δ.dictionaries code) σ env).map State.tree = Certified.run Δ code σ env :=
  link_eq _ _ _ _

theorem sound (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    let code := lower Δ.dictionaries I.code
    SafePrefix code.runtime (Δ.protocol.eval σ.outer) depth (run Δ code σ env) c.1 c.2 := by
  dsimp only
  rw [safe_iff,run_eq,lower,assemble_eq]
  exact Certified.sound depth valid ok instanceOf given

theorem closed (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ [] e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c) :
    let code := lower Δ.dictionaries I.code
    SafePrefix code.runtime (Δ.protocol.eval σ.outer) depth (run Δ code σ []) c.1 c.2 :=
  sound depth valid ok instanceOf (Certified.empty Δ σ)

theorem launch_iff (code : Certified.Code n Key) (log : Transcript n Key Word)
    (z : Head n Key Word) :
    let image := lower Δ.dictionaries code
    (∃ s, run Δ image σ env = some s ∧ Dialogue image.runtime log s z) ↔
    (∃ t, Certified.run Δ code σ env = some t ∧ Image.Dialogue code.runtime log t z) := by
  dsimp only
  rw [← run_eq]
  cases run Δ (lower Δ.dictionaries code) σ env <;>
    simp [dialogue_eq,lower,assemble_eq]

/-- No typing assumptions for this comparison. Failure to link, a host
diagnostic, and a runtime type error remain distinguishable. -/
theorem observations (Δ : Certified.Declarations n Key α) (Γ : Certified.Context n Key α)
    (e : Certified.Expr n Key) (σ : Assignment n Key α) (left right : List (Client n Key Word α))
    (env : Certified.Env n Key) (log : Transcript n Key Word) (z : Head n Key Word) :
    let code := lower Δ.dictionaries (Certified.emit Δ e left right)
    (∃ s, run Δ code σ env = some s ∧ Dialogue code.runtime log s z) ↔
    (∃ x, Certified.referenceRun Δ Γ e σ env = some x ∧
      Reference (Image.machine Δ.lib) log x z) := by
  exact (launch_iff _ log z).trans (Certified.observations Δ Γ e σ left right env log z)

omit [DecidableEq Key] in
theorem link_failed (Δ : Certified.Declarations n Key α) (Γ : Certified.Context n Key α)
    (e : Certified.Expr n Key) (σ : Assignment n Key α) (left right : List (Client n Key Word α))
    (env : Certified.Env n Key) :
    run Δ (lower Δ.dictionaries (Certified.emit Δ e left right)) σ env = none ↔
    Certified.referenceRun Δ Γ e σ env = none := by
  have eq := run_eq (Δ := Δ) (σ := σ) (env := env) (Certified.emit Δ e left right)
  rw [Certified.run,Certified.start_eq Δ Γ] at eq
  simpa using congrArg (· = none) eq |>.to_iff

theorem resume_twice {depth extra m d k} {s : State n Key}
    (good : Prefix R api (depth+1) c s)
    (head : drive R extra s = .request m d k)
    {v w : Item n Key}
    (first : Has (Image.machine R.tree.lib) api (api.output m.key) v.tree.read)
    (second : Has (Image.machine R.tree.lib) api (api.output m.key) w.tree.read) :
    Prefix R api depth c (reply k v) ∧ Prefix R api depth c (reply k w) := by
  have next := (good extra).2.2
  rw [head] at next
  have once (x : Item n Key)
      (hx : Has (Image.machine R.tree.lib) api (api.output m.key) x.tree.read) :
      Prefix R api depth c (reply k x) := by
    obtain ⟨t,hit,safe⟩ := next (.answer x) c (.answer hx)
    cases Option.some.inj hit
    exact safe
  exact ⟨once _ first,once _ second⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode
