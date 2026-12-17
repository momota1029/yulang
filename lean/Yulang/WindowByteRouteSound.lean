import Yulang.WindowByteRouteTrace

/-!
# Safety and replay at a finite address width

The address condition concerns the loaded library, not arbitrary integers
offered as handles. In an open program the imported data must have the
native representation. In particular an imported suspension cannot inject
a manufactured non-raw ask job into the middle of the dispatch loop.
Neither a provider nor a client is assumed to terminate.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing

open Image (Word)
open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreComp)
open Eager (BareEnv BareState BarePulse BareFeed BareTurns)

variable {n : Nat} {Key α : Type}
variable [DecidableEq Key] (R : Runtime n Key) (api : Interface n Key Word) (limit : Nat)

def Prefix : Nat → CoreComp n Key → State n Key → Prop
  | 0, _, s => BareState s ∧ s.Valid
  | depth+1, c, s => BareState s ∧ s.Valid ∧ ∀ extra,
    let h := (drive R limit extra s).1
    BarePulse h ∧ h.Valid ∧ Physical.Observed R api c h ∧
    (∀ a, h = .abort a → ∀ f, Calls.resume R limit h (some f) = (none,false)) ∧
    (∀ u, h = .step u → Prefix depth c u) ∧
    ∀ f d, BareFeed f → FeedValid f → Allowed R api c h.read (decode f) d →
      ∃ u, (Calls.resume R limit h (some f)).1 = some u ∧ Prefix depth d u

omit [DecidableEq Key] in
theorem abort (w : Word) (f : Feed n Key) :
    Calls.resume R limit (.abort w) (some f) = (none,false) := by
  rw [Calls.resume,Calls.continue_eq]
  cases f <;> rfl

theorem prefix_iff (fits : R.table.lib.size ≤ limit) (depth : Nat) (c : CoreComp n Key)
    (s : State n Key) :
    Prefix R api limit depth c s ↔ Eager.DirectPrefix R api depth c s := by
  induction depth generalizing c s with
  | zero => rfl
  | succ depth ih =>
    rw [Prefix,Eager.DirectPrefix]
    refine and_congr_right fun bare => and_congr_right fun _ => forall_congr' fun extra => ?_
    have advance (h : Pulse n Key) (f : Feed n Key) :=
      (Calls.resume_eq R limit fits h (some f)).1
    have inert (h : Pulse n Key) :
        (∀ a, h = .abort a → ∀ f, Calls.resume R limit h (some f) = (none,false)) ↔
        (∀ a, h = .abort a → ∀ f, Eager.advance R h (some f) = none) := by
      constructor
      · intro ok a eq f
        rw [← advance,ok a eq f]
      · rintro _ a rfl f
        exact abort R limit a f
    simp only [drive_eq R limit fits extra bare,Eager.Observed,advance,inert,ih,and_assoc]

open DictionaryParameters

variable {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : Assignment n Key α} {env : Certified.Env n Key}
    {I : Certified.Output n Key α} {c : CoreComp n Key}
    {left right : List (Session.Client n Key Word α)} {cut : Nat}

/-- The compiler contract specializes to *every* width large enough
for the loaded library. A width does not bound execution depth, integer
coordinates, the number of resumptions or negative release debt. -/
theorem sound
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env)
    (bindings : BareEnv (env.map putWork)) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ env = some s ∧ Bytecode.run Δ code σ env = some t ∧
      ∀ width, code.runtime.lib.size ≤ width →
        (∀ depth, Prefix machine (Δ.protocol.eval σ.outer) width depth c s) ∧
        ∀ turns actual, BareTurns (turns.map Trace.load) →
          (Replay.check code.runtime turns t actual ↔
            actual = measure machine width (turns.map Trace.load) (some s)) := by
  obtain ⟨s,t,start,other,good,log⟩ := Eager.direct_sound valid ok instanceOf given bindings
  refine ⟨s,t,start,other,fun width fits => ⟨?_,?_⟩⟩
  · exact fun depth => (prefix_iff _ _ _ fits depth c s).mpr (good depth)
  · intro turns actual clean
    have ready : Eager.Ready (some s) := by
      rintro _ eq; cases eq; exact (good 0).1
    rw [measure_eq _ _ fits _ ready clean,log _ _ clean]

theorem closed
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ [] e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ [] = some s ∧ Bytecode.run Δ code σ [] = some t ∧
      ∀ width, code.runtime.lib.size ≤ width →
        (∀ depth, Prefix machine (Δ.protocol.eval σ.outer) width depth c s) ∧
        ∀ turns actual, BareTurns (turns.map Trace.load) →
          (Replay.check code.runtime turns t actual ↔
            actual = measure machine width (turns.map Trace.load) (some s)) :=
  sound valid ok instanceOf (Certified.empty Δ σ) .nil

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing
