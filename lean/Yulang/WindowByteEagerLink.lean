import Yulang.WindowByteEagerDirect

/-!
# The direct driver's linking and safety interface

The linker always emits ordinary jobs when its incoming bindings are
ordinary jobs. The preservation proof includes the dictionary cache.
A closed launch needs no new premise. The unrestricted open interface,
including arbitrary imported chains, is `Eager.sound`.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open DictionaryParameters
open Roles (Goal Subst candidates)
open Image (Word)
open Byte (PC)
open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key α : Type}

theorem start_bare (R : Runtime n Key) (p : PC n Key Word)
    {xs : Env n Key} (h : BareEnv xs) : BareState (Trace.start R p xs) :=
  ⟨.code ((bare_globals R).append h),.empty⟩

theorem BareEnv.install (ps : List (PC n Key Word)) {xs : Env n Key} (h : BareEnv xs) :
    BareEnv (Physical.install ps xs) := by
  induction ps generalizing xs with
  | nil => exact h
  | cons p ps ih => exact ih (cons (.code h) h)

theorem BareEnv.capture (is : List Nat) {xs : Env n Key} (h : BareEnv xs) :
    BareEnv (Physical.capture xs is) := by
  intro x mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact h.get i

def BareCache (cache : Cache n Key) := ∀ q x, cache q = some x → BareWork x

theorem bare_args {xs : Env n Key} {cache : Cache n Key}
    (jobs : BareEnv xs) (methods : BareCache cache)
    (θ : Subst) (qs : List Goal) : ∀ ys, args cache θ xs qs = some ys → BareEnv ys := by
  induction qs with
  | nil => rintro _ h; cases h; exact jobs
  | cons q qs ih =>
    intro ys found
    rw [args] at found
    cases a : cache (q.subst θ) with
    | none => rw [a] at found; contradiction
    | some x =>
      cases b : args cache θ xs qs with
      | none => rw [a,b] at found; contradiction
      | some rest =>
        rw [a,b] at found
        cases found
        exact BareEnv.cons (methods _ _ a) (ih _ b)

variable (δ : Decls n Key Word) (σ : Assignment n Key α)

theorem bare_entry {xs : Env n Key} {cache : Cache n Key}
    (jobs : BareEnv xs) (ok : BareCache cache) (methods : Methods n Key) :
    BareCache (entry δ σ methods xs cache) := by
  intro g x found
  unfold entry at found
  cases c : candidates (scope δ σ).cores g with
  | nil => rw [c] at found; contradiction
  | cons i rest =>
    cases rest with
    | cons => rw [c] at found; contradiction
    | nil =>
      rw [c] at found
      dsimp only at found
      cases a : resolve methods i with
      | none => rw [a] at found; contradiction
      | some p =>
        cases b : args cache (premises i g) xs i.constraints with
        | none => rw [a,b] at found; contradiction
        | some ys =>
          rw [a,b] at found
          cases found
          exact .code (bare_args jobs ok _ _ _ b)

theorem bare_table {xs : Env n Key} (jobs : BareEnv xs)
    (methods : Methods n Key) (roots : List Goal) :
    BareCache (table δ σ methods xs roots) := by
  rw [table]
  generalize (closure δ σ roots).mergeSort before = gs
  induction gs with
  | nil => intro g x h; contradiction
  | cons g gs ih =>
    intro q x h
    simp only [order] at h
    split at h
    · exact bare_entry δ σ jobs ih methods _ _ h
    · exact ih _ _ h

theorem bare_link {xs : Env n Key} (jobs : BareEnv xs) (code : Bytecode.Code n Key) :
    Ready (link δ σ code xs) := by
  have start := (bare_globals (prepare code.runtime)).append jobs
  have helpers := BareEnv.install code.helpers (BareEnv.capture code.indices start)
  have cache := bare_table δ σ helpers code.methods code.roots
  intro t hit
  obtain ⟨ys,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨.code (bare_args start cache _ _ _ eq),.empty⟩

variable [DecidableEq Key] (R : Runtime n Key) (api : Interface n Key Word)

/-- A loaded schedule can exercise every public interaction, including
rejected calls. Its logged comparison has the same acceptance criterion
as the original replay checker. -/
theorem direct_start (table : Bytecode.Runtime n Key) (p : PC n Key Word)
    (args : Bytecode.Env n Key) (turns : List (Replay.Turn n Key))
    (actual : List (Replay.Measurement Key)) (jobs : BareEnv (Trace.arguments args))
    (ports : BareTurns (turns.map Trace.load)) :
    Replay.check table turns (Replay.start table p args) actual ↔
      actual = measure (prepare table) direct (turns.map Trace.load)
        (some (Trace.start (prepare table) p (Trace.arguments args))) :=
  direct_checked (prepare table) (Trace.loads turns)
    (Trace.start_related (prepare table) p (Trace.arguments_agree args))
    (start_bare _ _ jobs) ports actual

/-- All inputs offered at the public port are unwrapped. Arbitrary
higher-order answers, returned closures and multi-shot continuations
are included whenever their representation satisfies this invariant. -/
def DirectPrefix : Nat → CoreComp n Key → State n Key → Prop
  | 0, _, s => BareState s ∧ s.Valid
  | depth+1, c, s => BareState s ∧ s.Valid ∧ ∀ extra,
    let h := (drive R direct extra s).1
    BarePulse h ∧ h.Valid ∧ Observed R api c h ∧
    (∀ u, h = .step u → DirectPrefix depth c u) ∧
    ∀ f d, BareFeed f → FeedValid f → Allowed R api c h.read (decode f) d →
      ∃ u, advance R h (some f) = some u ∧ DirectPrefix depth d u

theorem direct_prefix {s : State n Key} (depth : Nat) (c : CoreComp n Key) (a : BareState s)
    (good : Prefix R api schedule depth c s) : DirectPrefix R api depth c s := by
  induction depth generalizing c s with
  | zero => exact ⟨a,good⟩
  | succ depth ih =>
    rw [Prefix] at good
    refine ⟨a,good.1,fun m => ?_⟩
    obtain ⟨v,obs,more,reply⟩ := good.2 m
    obtain ⟨b,same⟩ := bare_drive R m a
    rw [← same] at v obs more reply
    refine ⟨b,v,obs,?_,?_⟩
    · intro u h
      rw [h] at b
      exact ih c b (more _ h)
    · intro f d vf valid legal
      obtain ⟨u,hit,step⟩ := reply f d valid legal
      have incoming : Inputs (some f) := by rintro y w; cases w; exact vf
      exact ⟨u,hit,ih d (bare_advance R b incoming _ hit) step⟩

variable {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : Assignment n Key α} {env : Certified.Env n Key}
    {I : Certified.Output n Key α} {c : CoreComp n Key}
    {left right : List (Session.Client n Key Word α)} {cut : Nat}

/-- The certificate also checks untyped and rejected inputs. The extra
condition for this specialization concerns external representation
only. No condition on generated closures or captured continuations is
assumed. -/
theorem direct_sound
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env)
    (bindings : BareEnv (env.map putWork)) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ env = some s ∧ Bytecode.run Δ code σ env = some t ∧
      (∀ depth, DirectPrefix machine (Δ.protocol.eval σ.outer) depth c s) ∧
      ∀ turns actual, BareTurns (turns.map Trace.load) →
        (Replay.check code.runtime turns t actual ↔
         actual = measure machine direct (turns.map Trace.load) (some s)) := by
  let code := lower Δ.dictionaries I.code
  obtain ⟨s,t,start,other,good,log⟩ := sound valid ok instanceOf given
  have plain := bare_link Δ.dictionaries σ bindings code s start
  refine ⟨s,t,start,other,fun depth => direct_prefix _ _ depth c plain (good depth),
    fun turns actual shape => ?_⟩
  have input : Ready (some s) := by rintro _ h; cases h; exact plain
  rw [log,direct_measure _ _ input shape,measure_eq _ _ (b := some s) rfl]

theorem direct_closed
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ [] e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ [] = some s ∧ Bytecode.run Δ code σ [] = some t ∧
      (∀ depth, DirectPrefix machine (Δ.protocol.eval σ.outer) depth c s) ∧
      ∀ turns actual, BareTurns (turns.map Trace.load) →
        (Replay.check code.runtime turns t actual ↔
         actual = measure machine direct (turns.map Trace.load) (some s)) :=
  direct_sound valid ok instanceOf (Certified.empty Δ σ) .nil

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
