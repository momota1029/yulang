import Yulang.SequentialLink
import Yulang.ExternalCut

/-!
# Two obstructions at an arbitrary higher-order host boundary

The typing premises still imply SafePrefix. They do not supply an
implementation of an opaque slot. First, a nonmonotone client need not
have even a single eventual machine for its public observations. Second,
monotonicity of a host by itself does not give a machine implementation
of its behavior on *all* related, well-typed arguments.
-/
namespace Yulang.UnifiedInference.SequentialExecution.External

open OperationalTyping (Shape Env)
open PartialEvaluation (Result Val thenDo stop done Good)
open InfiniteOperationalCorrespondence (Model rowView)
open RecursiveExecution (Exchange Replay Permitted Extends ExtEnv ExtVal)
open TypedRun (Executes Tracks Related)
open DictionaryParameters (ValidDecls assign)
open QualifiedExecution (scheme)

/-- A single machine cannot give two different final objects on the
same interaction history. There are no budget or typing premises. -/
theorem final_unique {n : Nat} {Key A : Type} [DecidableEq Key] {s : Shape}
    {j x y : Job n Key A s} {log : List (Exchange n Key A)} {v w : Object n Key A s}
    (a : Walk j log x) (b : Walk j log y)
    (returned : next x = .finished v) (other : next y = .finished w) : v = w := by
  induction a with
  | here =>
    cases b with
    | here => rw [returned] at other; cases other; rfl
    | step step => rw [returned] at step; contradiction
  | step step _ ih =>
    cases b with
    | here => rw [step] at other; contradiction
    | step right rest => rw [step] at right; cases right; exact ih rest returned
    | answer req => rw [step] at req; contradiction
  | answer req _ ih =>
    cases b with
    | step step => rw [req] at step; contradiction
    | answer right rest => rw [req] at right; cases right; exact ih rest returned

open QualifiedExecution.ExternalCut

def roundTrip : Exchange 1 Nat Atom := ⟨Directed.raw 7, value false, value false⟩

theorem allowed : Permitted api [roundTrip] := by
  intro e mem
  cases List.mem_singleton.mp mem
  exact .scalar

theorem one_answer (b : Bool) :
    Replay (answer b) [roundTrip] (done (value b)) :=
  .step (e := roundTrip) (cont := fun _ => done (value b)) .done

/-- Only a one-way simulation, only for final booleans, only for
one admissible question and reply, and only from a chosen depth on. -/
def Covers (j : Job 1 Nat Atom .atom) (start : Nat) :=
  ∀ k ≥ start, ∀ b, Replay (trace k) [roundTrip] (done (value b)) →
    ∃ x, Walk j [roundTrip] x ∧ next x = .finished (.atom (value b))

theorem no_machine (j : Job 1 Nat Atom .atom) (start : Nat) : ¬ Covers j start := by
  intro covers
  obtain ⟨x, a, atX⟩ := covers (start + 2) (by omega) (alternating start) (one_answer _)
  obtain ⟨y, b, atY⟩ := covers (start + 3) (by omega) (alternating (start + 1)) (one_answer _)
  have eq := final_unique a b atX atY
  rw [alternating] at eq
  cases h : alternating start <;> rw [h] at eq <;> cases eq

theorem covers_of_runs {j : Job 1 Nat Atom .atom} {start : Nat}
    (runs : ∀ k ≥ start, Executes k api output j (trace k)) : Covers j start := by
  intro k le b seen
  obtain ⟨x, path, ok⟩ := (runs k le).replay seen allowed
  cases ok with
  | value steps finished rel =>
    rename_i _ v
    cases v
    cases (TypedRun.atom_iff.mp rel).1
    exact ⟨_, (path.after steps).walk, finished⟩

/-- Even the successful, published, safe §6 client has no machine
reproducing these eventual observations. Every run below is linked
using the same actual inputs and the same declarations. -/
theorem unrestricted (cut : Nat) :
    ∃ sc, ValidDecls db ∧
      Assurance.build db sig [7] tag cut locals ctx source = some (compiled,sc) ∧
      QualifiedExecution.Instance db sc caller output ∧
      QualifiedExecution.EnvRel db port locals ctx caller supplied ∧
      Assurance.SafePrefix db sig [7] tag locals ctx source compiled caller supplied output ∧
      (∀ k, runAt k = some (trace k)) ∧
      ∀ j start, ¬ (∀ k ≥ start, Executes k api output j (trace k)) := by
  obtain ⟨valid, checked, typed, inputs, _⟩ := counterexample
  have built : Assurance.build db sig [7] tag cut locals ctx source =
      some (compiled, QualifiedSession.publish cut db (scheme db frame compiled)) := by
    rw [Assurance.algorithm, checked]
    rfl
  exact ⟨_, valid, built, (Assurance.instance_iff built).mpr typed, inputs,
    Assurance.sound valid checked typed inputs, linked,
    fun j start runs => no_machine j start (covers_of_runs runs)⟩

/-- Try a callback on a nonboolean packet and expose any resulting
boolean. The projection discards everything outside the promised
codomain, so both the type test and the unfolding test accept it. -/
def project : Result 1 Nat Atom .atom → Result 1 Nat Atom .atom
  | .pure (some (.leaf b)) => done (value b)
  | _ => stop

def sample (input : Result 1 Nat Atom fn) : Result 1 Nat Atom .atom :=
  project (thenDo input fun f => f (done .empty))

def extra : Env (Result 1 Nat Atom) (FieldInference.shapes locals) :=
  Env.cons (s := host) (done sample) Env.nil

theorem sample_typed : Good api external (s := host) (done sample) := by
  intro arg _
  unfold sample project
  split
  · exact PartialEvaluation.atom_iff.mpr .scalar
  · trivial

theorem extra_typed : QualifiedExecution.EnvRel db port locals ctx caller extra := by
  let η := assign db caller caller.nominal ∘ Sum.inr
  have base : PartialEvaluation.Supplies api [] (Env.nil : Env (Result 1 Nat Atom) []) :=
    fun i => nomatch i
  exact ⟨[.mono external], (RecursiveEffects.EnvRel.nil (Model 1 Nat) (rowView 1 Nat)
    api.ops η).mono hostTy, base.mono external (s := host) (done sample) sample_typed⟩

theorem project_mono {x y : Result 1 Nat Atom .atom} (lifted : Extends (ExtVal .atom) x y) :
    Extends (ExtVal .atom) (project x) (project y) := by
  cases lifted with
  | cut => exact .cut
  | request => exact .cut
  | @value u v eq =>
    change u = v at eq
    cases eq
    cases u
    · exact .value rfl
    all_goals exact .cut

theorem sample_mono : ExtVal host sample sample := by
  intro x y more
  have lifted : Extends (ExtVal .atom) (thenDo x fun f => f (done .empty))
      (thenDo y fun f => f (done .empty)) :=
    more.bind _ _ fun _ _ le => le _ _ (.value rfl)
  exact project_mono lifted

theorem extra_mono : ExtEnv extra extra := by
  have nil : ExtEnv (Env.nil : Env (Result 1 Nat Atom) []) Env.nil := fun i => nomatch i
  intro s i
  exact nil.cons (s := host) (.value sample_mono) i

/-- An ordinary strict closure with body "let _ = x in true". -/
def closure : Object 1 Nat Atom fn :=
  .closure (.letE (.var .here) (.lit (value true))) empty

def choose (b : Bool) : Atom → Result 1 Nat Atom .atom
  | .empty => done (value b)
  | _ => done (value true)

def test (b : Bool) (input : Result 1 Nat Atom .atom) := thenDo input (choose b)

/-- Neither test inspects a cut, changes a request, or breaks
monotonicity, even on shape-correct but ill-typed arguments. -/
theorem test_mono (b : Bool) : ExtVal fn (test b) (test b) := by
  intro x y more
  apply more.bind
  intro u v eq
  change u = v at eq
  cases eq
  cases u <;> exact .value rfl

theorem choose_typed {w : Atom} (b : Bool) (ok : OperationPackets.Fits atom.1 (api.describe w)) :
    choose b w = done (value true) := by
  cases w
  all_goals try rfl
  cases ok

theorem agree {x : Result 1 Nat Atom .atom} (ok : Good api atom x) :
    test true x = test false x := by
  cases x with
  | pure o => cases o with
    | none => rfl
    | some w =>
      change choose true w = choose false w
      have scalar := PartialEvaluation.atom_iff.mp ok
      rw [choose_typed true scalar, choose_typed false scalar]
  | request => exact False.elim ok.1

theorem test_typed (b : Bool) : Good api callback (s := fn) (done (test b)) := by
  intro t ok
  cases t with
  | pure o => cases o with
    | none => trivial
    | some w =>
      change Good api atom (s := .atom) (choose b w)
      rw [choose_typed b (PartialEvaluation.atom_iff.mp ok)]
      exact PartialEvaluation.atom_iff.mpr .scalar
  | request => exact False.elim ok.1

theorem represents (b : Bool) (k : Nat) :
    Related k api callback.1 fn closure (test b) := by
  intro j t typed
  let env : Store 1 Nat Atom [.atom] := extend (s := .atom) j empty
  have arg : Executes k api atom (.eval (.var .here) env) t := .ordinary rfl typed
  refine Tracks.ordinary (x := .chain (.eval (.var .here) env) (.letE (.lit (value true)) env))
    rfl ?_
  apply TypedRun.sequence_pure (ty := atom.1) arg _ (choose b) _ (by intros; rfl)
  intro v w rel
  cases v
  rw [choose_typed b (TypedRun.atom_iff.mp rel).2]
  exact .ordinary rfl (.returned (TypedRun.atom_iff.mpr ⟨rfl, .scalar⟩))

theorem separates (b : Bool) : sample (done (test b)) = done (value b) := rfl

theorem no_object (k : Nat) (f : Object 1 Nat Atom host) :
    ¬ Related k api external.1 host f sample := by
  intro hostOk
  have invoke (b : Bool) : ∃ x, Walk (call f (.value closure)) [] x ∧
      next x = .finished (.atom (value b)) := by
    have run := hostOk (.value closure) (done (test b)) (.returned (represents b k))
    rw [separates] at run
    cases run with
    | value path endAt rel =>
      rename_i _ obj
      cases obj
      cases (TypedRun.atom_iff.mp rel).1
      exact ⟨_, path.walk, endAt⟩
  obtain ⟨x, first, a⟩ := invoke true
  obtain ⟨y, second, b⟩ := invoke false
  cases final_unique first second a b

theorem no_inputs (k : Nat) (jobs : Linked.Jobs 1 Nat Atom locals) :
    ¬ Packets.Inputs tag sig caller.outer (Γ := locals) k ctx
      (assign db caller caller.nominal ∘ Sum.inr) jobs.get extra := by
  rintro ⟨bs, related, holds⟩
  have h := (RecursiveEffects.Scheme.holds_mono (Model 1 Nat) (rowView 1 Nat)
    (assign db caller caller.nominal ∘ Sum.inr) hostTy external).mpr
    (show Inference.Comp.le (Model 1 Nat) external external from ⟨.refl _, fun _ => id⟩)
  have run : Executes k api external (s := host) (jobs .here) (done sample) :=
    holds .here external ((related 0 _).mp h)
  cases run with
  | value _ _ rel => exact no_object k _ rel

theorem values_only {s : Shape} (i : OperationalTyping.Var (FieldInference.shapes locals) s) :
    ∃ v, extra i = done v := by
  cases i with
  | here => exact ⟨sample,rfl⟩
  | there i => exact nomatch i

/-- The four safety premises and even ExtEnv all hold. This rules out
deriving the *input implementation* required by Linked.sound. The
public results of this particular client may still admit a machine. -/
theorem monotone_boundary (cut : Nat) :
    ∃ sc, ValidDecls db ∧
      Assurance.build db sig [7] tag cut locals ctx source = some (compiled,sc) ∧
      QualifiedExecution.Instance db sc caller output ∧
      QualifiedExecution.EnvRel db port locals ctx caller extra ∧ ExtEnv extra extra ∧
      (∀ {s} (i : OperationalTyping.Var (FieldInference.shapes locals) s), ∃ v, extra i = done v) ∧
      Assurance.SafePrefix db sig [7] tag locals ctx source compiled caller extra output ∧
      ∀ k (jobs : Linked.Jobs 1 Nat Atom locals),
        ¬ Packets.Inputs tag sig caller.outer (Γ := locals) k ctx
          (assign db caller caller.nominal ∘ Sum.inr) jobs.get extra := by
  obtain ⟨valid, checked, typed, _⟩ := counterexample
  have built : Assurance.build db sig [7] tag cut locals ctx source =
      some (compiled, QualifiedSession.publish cut db (scheme db frame compiled)) := by
    rw [Assurance.algorithm, checked]
    rfl
  exact ⟨_, valid, built, (Assurance.instance_iff built).mpr typed, extra_typed, extra_mono,
    fun i => values_only i, Assurance.sound valid checked typed extra_typed, no_inputs⟩

end Yulang.UnifiedInference.SequentialExecution.External
