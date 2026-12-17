import Yulang.WindowByteEagerTrace

/-!
# From four premises to every eager prefix

Eager and delayed states agree on representation validity even for bad
slices. Neither direction of the prefix equivalence needs a validity or
typing premise. Arbitrary incoming nested jobs remain admissible.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open Image (Word)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationPackets (Interface)
open Trace (Plan)

variable {n : Nat} {Key α : Type}

private theorem unpush {s : Stack n Key} {f : Cell n Key}
    (h : StackValid (push s f)) : StackValid s ∧ f.Valid := by
  obtain ⟨valid,live⟩ := h
  rw [push_eq] at live
  refine ⟨⟨?_,fun g m => live g (List.mem_append_left _ m)⟩,live f (by simp)⟩
  unfold Physical.push at valid
  split at valid
  · obtain ⟨old,_⟩ := Storage.Stack.ready valid
    rwa [Storage.Stack.delimiter,Storage.Stack.push,Storage.Stack.old_frozen] at old
  · obtain ⟨old,fresh⟩ := Storage.Stack.ready valid
    intro w mem
    rw [Storage.Stack.parts,Storage.Stack.seal] at mem
    rcases List.mem_append.mp mem with left | right
    · exact old _ left
    · split at right
      · contradiction
      · next ne =>
        have ww : w = ⟨s.fresh,0,s.fresh.size⟩ := List.mem_singleton.mp right
        subst w
        refine ⟨Nat.pos_of_ne_zero ne,Nat.le_refl _,?_⟩
        have shape := fresh (by simp [Storage.Stack.push])
        rw [Storage.Stack.push,Array.toList_push] at shape
        simp only [Storage.Window.cells,← Array.length_toList,List.take_length,List.drop_zero]
        intro g mem
        apply shape
        generalize s.fresh.toList = xs at mem ⊢
        cases xs with
        | nil => contradiction
        | cons => exact List.mem_append_left _ mem

theorem expose_iff (x : Work n Key) (s : Stack n Key) :
    (expose x s).Valid ↔ (State.mk x s).Valid := by
  refine ⟨?_,fun h => expose_valid h.1 h.2⟩
  cases x with
  | frame x f =>
    rw [expose,expose_iff x]
    intro h
    obtain ⟨vs,vf⟩ := unpush h.2
    exact ⟨.frame h.1 vf,vs⟩
  | _ => exact id

theorem valid_iff {s t : State n Key} (rep : normalize s = normalize t) :
    s.Valid ↔ t.Valid := by
  rw [← show (normalize s).Valid ↔ s.Valid from expose_iff _ _,rep]
  exact expose_iff _ _

theorem pulse_valid (p : Pulse n Key) : (pulse p).Valid ↔ p.Valid := by
  cases p with
  | step => exact expose_iff _ _
  | _ => rfl

variable [DecidableEq Key]
variable (R : Runtime n Key) (api : Interface n Key Word)
variable (next : State n Key → Plan n Key)

/-- Include rejected exchanges of a trap using the new driver itself. -/
def Observed (c : CoreComp n Key) (h : Pulse n Key) : Prop :=
  Physical.Observed R api c h ∧
    ∀ a, h = .abort a → ∀ f, advance R h (some f) = none

def Prefix : Nat → CoreComp n Key → State n Key → Prop
  | 0, _, s => s.Valid
  | depth+1, c, s => s.Valid ∧ ∀ extra,
    let h := (drive R next extra s).1
    h.Valid ∧ Observed R api c h ∧
    (∀ u, h = .step u → Prefix depth c u) ∧
    ∀ f d, FeedValid f → Allowed R api c h.read (decode f) d →
      ∃ u, advance R h (some f) = some u ∧ Prefix depth d u

private theorem obs (c : CoreComp n Key) (h : Pulse n Key) :
    Physical.Observed R api c (pulse h) ↔ Physical.Observed R api c h := by
  cases h <;> first | rfl | simp [Physical.Observed,pulse]

theorem observed_iff (c : CoreComp n Key) {p q : Pulse n Key} (eq : pulse p = pulse q) :
    Observed R api c p ↔ Physical.Observed R api c q := by
  rw [Observed,← obs R api c p,eq,obs]
  exact and_iff_left (by rintro a rfl f; rfl)

omit [DecidableEq Key] in
private theorem steps (A B : State n Key → Prop) {p q : Pulse n Key}
    (eq : pulse p = pulse q)
    (ih : ∀ {s t}, normalize s = normalize t → (A s ↔ B t)) :
    (∀ u, p = .step u → A u) ↔ (∀ u, q = .step u → B u) := by
  cases p <;> cases q <;> simp only [pulse] at eq <;> try contradiction
  all_goals simp
  exact ih (Pulse.step.inj eq)


theorem prefix_iff (depth : Nat) (c : CoreComp n Key)
    {s t : State n Key} (rep : normalize s = normalize t) :
    Prefix R api schedule depth c s ↔ Physical.Prefix R api depth c t := by
  induction depth generalizing c s t with
  | zero => exact valid_iff rep
  | succ depth ih =>
    rw [Prefix,Physical.Prefix]
    refine and_congr (valid_iff rep) (forall_congr' fun m => ?_)
    have same := pulse_eq R m rep
    dsimp only
    rw [← pulse_valid,same,pulse_valid,read_eq R m rep]
    refine and_congr_right fun _ => and_congr (observed_iff R api c same)
      (and_congr (steps _ _ same (ih c)) ?_)
    constructor
    · intro answer f d vf legal
      obtain ⟨a,hit,good⟩ := answer f d vf legal
      have eq := feed_eq R same f
      rw [hit,Option.map_some] at eq
      obtain ⟨b,recv,link⟩ := Option.map_eq_some_iff.mp eq.symm
      exact ⟨b,recv,(ih d link.symm).mp good⟩
    · intro answer f d vf legal
      obtain ⟨b,hit,good⟩ := answer f d vf legal
      have eq := feed_eq R same f
      rw [hit,Option.map_some] at eq
      obtain ⟨a,recv,link⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨a,recv,(ih d link).mpr good⟩

theorem reference (log : Transcript n Key Word) (z : Head n Key Word)
    {s : State n Key} (valid : s.Valid) :
    Dialogue R schedule log s z ↔ Reference (Image.machine R.table.tree.lib) log s.read z :=
  (dialogue_iff R log z (s := s) (t := s) rfl).trans (Physical.dialogue_iff R log z valid)

/-- All four original premises, including arbitrary related external
closures. Higher-order jobs imported with pending frames pass through
the compatibility entry. Introspection of the returned state does not
enter into the equivalence of visible logs. -/
theorem sound {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : DictionaryParameters.Assignment n Key α}
    {env : Certified.Env n Key} {I : Certified.Output n Key α}
    {c : CoreComp n Key}
    {left right : List (Session.Client n Key Word α)} {cut : Nat}
    (valid : DictionaryParameters.ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ env = some s ∧ Bytecode.run Δ code σ env = some t ∧
      (∀ depth, Prefix machine (Δ.protocol.eval σ.outer) schedule depth c s) ∧
      ∀ turns actual, Replay.check code.runtime turns t actual ↔
        actual = measure machine schedule (turns.map Trace.load) (some s) := by
  obtain ⟨s,t,start,other,good,log⟩ := Trace.sound valid ok instanceOf given
  refine ⟨s,t,start,other,fun depth => ?_,fun turns actual => ?_⟩
  · exact (prefix_iff _ _ depth c (s := s) (t := s) rfl).mpr (good depth)
  · rw [log,measure_eq _ _ (b := some s) rfl]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
