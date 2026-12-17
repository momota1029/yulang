import Yulang.AssuredInference

/-!
# The finite observations promised at the language boundary

Look at `Observed` and `Prefix` before `safe_prefix`. The statement
constrains the result of running the concrete machine. In particular,
a transition that cannot supply a requested continuation cannot satisfy
the definition by having no successor. Every legal feed must succeed.
-/
namespace Yulang.UnifiedInference.Certified

open ArrowPackets ArrowPackets.Windows ArrowPackets.Windows.Image
open DictionaryParameters (Decls Assignment ValidDecls)
open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open QualifiedJudgment (Agrees Bindings)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}

variable [DecidableEq Key]
    (R : Runtime n Key) (api : Interface n Key Word)

def Observed (c : CoreComp n Key) (h : Pulse n Key Word) : Prop :=
  h ≠ .error ∧
  (∀ a, h = .abort a → (∃ text, a = .str text) ∧ ∀ f, feed R h f = none) ∧
  (∀ v, h = .done v → Has (machine R.lib) api c.1 v.read) ∧
  ∀ m d k, h = .request m d k →
    c.2 m ∧ Has (machine R.lib) api (api.input m.key) d.read ∧
    Has (machine R.lib) api
      (.arrow (api.output m.key) InfiniteRowHygiene.emptyRow c.1 c.2) (Item.resume k).read

/-- Each observation takes at least one pulse. A driver may combine
arbitrarily many internal steps, so single stepping (extra = 0) and
all other finite schedules are covered by the same quantification. -/
def Prefix : Nat → CoreComp n Key → State n Key Word → Prop
  | 0, _, _ => True
  | depth+1, c, s => ∀ extra,
    let h := drive R extra s
    Observed R api c h ∧
    (∀ t, h = .step t → Prefix depth c t) ∧
    ∀ f d, Legal R api c h f d →
      ∃ t, feed R h f = some t ∧ Prefix depth d t

/-- Even at depth zero a missing link is a failure. -/
def SafePrefix (depth : Nat) (result : Option (State n Key Word))
    (a : CoreType n Key) (row : RecursiveRows.SetRow n Key) :=
  ∃ start, result = some start ∧ Prefix R api depth (a,row) start

variable {R api} {c : CoreComp n Key} {s : State n Key Word}

theorem observed {h : Pulse n Key Word} (ok : Progress (machine R.lib) api c h) :
    Observed R api c h := by
  refine ⟨?_,?_,?_,?_⟩
  · intro bad
    subst h
    exact ok
  · intro a head
    subst h
    refine ⟨?_,fun _ => rfl⟩
    change tag a = .str at ok
    cases a <;> simp_all [tag]
  · intro v head
    subst h
    exact ok
  · intro m d k head
    subst h
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

theorem safe_prefix (safe : Image.SafeState R api c s) (depth : Nat) :
    Prefix R api depth c s := by
  induction depth generalizing c s with
  | zero => trivial
  | succ depth ih =>
    intro extra
    have shows := Image.progress (R := R) safe.typed extra
    refine ⟨observed shows,?_,?_⟩
    · intro t h
      exact ih (safe.preserve (.step .refl h))
    · intro f d legal
      obtain ⟨u,hit,next⟩ := safe.response legal
      exact ⟨u,hit,ih next⟩

/-- A type-correct client of a function or a packet cannot get stuck
merely because it used another reply at the same suspended state first. -/
theorem resume_twice {depth m out k d}
    (good : Prefix R api (depth+1) c s)
    (head : drive R m s = .request out d k)
    {v w : Item n Key Word}
    (first : Has (machine R.lib) api (api.output out.key) v.read)
    (second : Has (machine R.lib) api (api.output out.key) w.read) :
    Prefix R api depth c (reply k v) ∧ Prefix R api depth c (reply k w) := by
  have next := (good m).2.2
  rw [head] at next
  have once (x : Item n Key Word)
      (hx : Has (machine R.lib) api (api.output out.key) x.read) :
      Prefix R api depth c (reply k x) := by
    obtain ⟨t,hit,safe⟩ := next _ _ (.answer hx)
    cases Option.some.inj hit
    exact safe
  exact ⟨once _ first,once _ second⟩

end Yulang.UnifiedInference.Certified
