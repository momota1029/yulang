import Yulang.PrimitiveArguments
import Yulang.SequentialLink

/-!
# Open clients with concrete host primitives

The host supplies ordinary data, products, and curried operations over
structured public data. It evaluates an argument once, may issue
requests, inspect replies, and return any further host value. Its
request tree has no cut constructor. Recursion, suspension, and multiple
resumptions on the client side remain unrestricted.

The host interface does not expose a client callback for arbitrary
testing. In particular it cannot send an ill-typed probe to a callback.
This is a representation of a class of foreign imports, with neither
a monotonicity hypothesis nor a machine supplied as part of its type.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Primitives

open Directed OperationalTyping
open FieldInference (Layout shapes)
open DictionaryParameters (Assignment Decls ValidDecls)
open QualifiedExecution (Artifact Source)
open QualifiedExecution.ProductPackets
open RecursiveExecution (Ctx ExtEnv Extends ExtVal)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open PartialEvaluation (Member Val Good Result thenDo done)
open OperationPackets (Interface)
open TypedRun (Tracks Related Executes)
open Linked (Jobs Adequate)

variable {n : Nat} {Key Leaf Atom α D : Type} {Γ : List Layout} {s : Shape}

abbrev Plan (n : Nat) (Key Atom D : Type) := Computation n Key Atom Atom D

def Datum (n : Nat) (Key Atom : Type) : Shape → Type
  | .atom => Atom
  | .pair a b => Datum n Key Atom a × Datum n Key Atom b
  | .arrow a b => Payload Atom a → Plan n Key Atom (Datum n Key Atom b)

def meaning (f : D → Val n Key Atom s) : Plan n Key Atom D → Result n Key Atom s
  | .pure v => done (f v)
  | .request m d k => .request m d (fun z => meaning f (k z))

def execute (f : D → Object n Key Atom s) : Plan n Key Atom D → Job n Key Atom s
  | .pure v => .value (f v)
  | .request m d k => .ask m d (fun z => execute f (k z))

def denote : (s : Shape) → Datum n Key Atom s → Val n Key Atom s
  | .atom, v => v
  | .pair a b, v => (denote a v.1, denote b v.2)
  | .arrow a b, f => fun t => thenDo t
      (fun v => meaning (denote b) (f (RecursiveExecution.Limit.read a v)))

def machine : (s : Shape) → Datum n Key Atom s → Object n Key Atom s
  | .atom, v => .atom v
  | .pair a b, v => .pair (machine a v.1) (machine b v.2)
  | .arrow a b, f => primitive a (fun z => execute (machine b) (f z))

theorem plan_ext {f : D → Val n Key Atom s} (stable : ∀ d, ExtVal s (f d) (f d))
    (p : Plan n Key Atom D) : Extends (ExtVal s) (meaning f p) (meaning f p) := by
  induction p with
  | pure d => exact .value (stable d)
  | request _ _ _ ih => exact .request ih

theorem datum_ext (d : Datum n Key Atom s) : ExtVal s (denote s d) (denote s d) := by
  induction s with
  | atom => rfl
  | pair _ _ l r => exact ⟨l d.1, r d.2⟩
  | arrow a b _ ih =>
    intro t u h
    apply h.bind
    intro x y same
    rw [RecursiveExecution.Limit.read_eq same]
    exact plan_ext ih _

variable [DecidableEq Key] {api : Interface n Key Atom} {k : Nat} {b : CoreComp n Key}

theorem realizes {f : D → Val n Key Atom s} {g : D → Object n Key Atom s}
    (values : ∀ d, Member api b.1 s (f d) → Related k api b.1 s (g d) (f d))
    (p : Plan n Key Atom D) (good : Good api b (meaning f p)) :
    Executes k api b (execute g p) (meaning f p) := by
  induction p with
  | pure d => exact .returned (values _ good)
  | request _ _ _ ih =>
    exact .request .here rfl good.1 good.2.1 (fun z ok => ih z (good.2.2 z ok))

theorem execute_view {f : D → Val n Key Atom s} {g : D → Object n Key Atom s}
    (eq : ∀ d, read k (g d) = f d) (p : Plan n Key Atom D) :
    view k (execute g p) = meaning f p := by
  induction p with
  | pure d => exact congrArg done (eq d)
  | request _ _ _ ih => exact congrArg (Computation.request _ _) (funext ih)

/-- Even untyped probes see the same result of a primitive at every
budget. Its argument's own cuts still propagate. -/
theorem machine_read (k : Nat) (d : Datum n Key Atom s) :
    read k (machine s d) = denote s d := by
  induction s with
  | atom => rfl
  | pair _ _ l r => exact Prod.ext (l d.1) (r d.2)
  | arrow a b _ r =>
    rw [machine, primitive_read]
    funext t
    apply congrArg (thenDo t)
    funext v
    exact execute_view r _

theorem same (d : Datum n Key Atom s) : TypedRun.Same (machine s d) (denote s d) := by
  unfold TypedRun.Same
  rw [machine_read]

/-- Typed foreign values admit a sequential realization at every
unfolding depth. In arrow position this quantifies over all related
caller arguments, including arbitrary requests and cuts. -/
theorem related (d : Datum n Key Atom s) {ty : CoreType n Key}
    (ok : Member api ty s (denote s d)) : Related k api ty s (machine s d) (denote s d) := by
  induction s generalizing ty with
  | atom => exact TypedRun.atom_iff.mpr ⟨rfl, PartialEvaluation.atom_iff.mp ok⟩
  | pair x y l r =>
    induction ty with
    | top => exact same d
    | union _ _ a b => exact Or.imp a b ok
    | inter _ _ a b => exact ⟨a ok.1, b ok.2⟩
    | pair => exact ⟨l d.1 ok.1, r d.2 ok.2⟩
    | _ => exact False.elim ok
  | arrow x y _ r =>
    induction ty with
    | top => exact same d
    | union _ _ a b => exact Or.imp a b ok
    | inter _ _ a b => exact ⟨a ok.1, b ok.2⟩
    | arrow a l b u =>
      intro j t arg
      exact strict (source := (a,l)) (target := (b,u))
        (fun z => meaning (denote y) (d z)) (fun z => execute (machine y) (d z))
        (fun z h => realizes (fun v hv => r v hv) (d z) h) arg ok
    | _ => exact False.elim ok

abbrev Imports (n : Nat) (Key Atom : Type) (Γ : List Layout) :=
  Env (fun s => Plan n Key Atom (Datum n Key Atom s)) (shapes Γ)

def values (ports : Imports n Key Atom Γ) : Env (Result n Key Atom) (shapes Γ) :=
  ⟨fun {s} i => meaning (denote s) (ports i)⟩

def jobs (ports : Imports n Key Atom Γ) : Jobs n Key Atom Γ :=
  ⟨fun {s} i => execute (machine s) (ports i)⟩

theorem jobs_view (k : Nat) (ports : Imports n Key Atom Γ) :
    (⟨fun i => view k (jobs ports i)⟩ : Env (Result n Key Atom) (shapes Γ)) = values ports := by
  apply congrArg Env.mk
  funext s i
  exact execute_view (machine_read k) (ports i)

omit [DecidableEq Key] in
theorem monotone (ports : Imports n Key Atom Γ) : ExtEnv (values ports) (values ports) :=
  fun i => plan_ext datum_ext (ports i)

variable {sig : QualifiedExecution.ProductPackets.Signature Key α} {keys : List Key}
  {tag : Leaf → Inference.Base} {δ : Decls n Key (Data Leaf)} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {σ : Assignment n Key α} {c : CoreComp n Key}
  {cut : Nat} {sc : QualifiedExecution.Scheme n Key α}

theorem realized (ports : Imports n Key (Data Leaf) Γ)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ (values ports)) :
    ∀ k, Packets.Inputs tag sig σ.outer (Γ := Γ) k ctx
      (DictionaryParameters.assign δ σ σ.nominal ∘ Sum.inr) (jobs ports).get (values ports) := by
  obtain ⟨bs, matched, supplied⟩ := inputs
  exact fun _ => ⟨bs, matched, fun i t lookup =>
    realizes (fun d h => related d h) (ports i) (supplied i t lookup)⟩

/-- The original four premises for an open client. Slot types and
allowed rows still come entirely from the ordinary environment check.
The one linked job works for every budget and every permitted path. -/
theorem sound (ports : Imports n Key (Data Leaf) Γ)
    (valid : ValidDecls δ) (ok : Assurance.build δ sig keys tag cut Γ ctx src = some (out,sc))
    (typed : QualifiedExecution.Instance δ sc σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ (values ports)) :
    Assurance.SafePrefix δ sig keys tag Γ ctx src out σ (values ports) c ∧
    Linked.Methods δ sig keys tag (Γ := Γ) out σ ∧
    ∃ seq, Assurance.Observations δ sig keys tag Γ out σ (values ports) c seq ∧
      (∀ d, RecursiveExecution.Limit.Safe ((protocol tag sig).eval σ.outer) c d seq) ∧
      ∀ bad, ∃ j, Linked.run bad sig keys δ Γ out σ (jobs ports) = some j ∧
        Adequate ((protocol tag sig).eval σ.outer) c j seq := by
  have member := (Assurance.instance_iff ok).mp typed
  rw [Assurance.algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨safe, methods, seq, obs, links⟩ := Linked.sound valid checked member inputs
  exact ⟨safe, methods, seq, obs, (obs.limits (monotone ports)).safe,
    links (jobs ports) (realized ports inputs)⟩

end Yulang.UnifiedInference.SequentialExecution.Primitives
