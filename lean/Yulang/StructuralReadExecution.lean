import Yulang.StructuralReadCore
import Yulang.AssuranceLimit

/-!
A strict application of two externally supplied computations in the
resolved §6 language. The only local expression is the ordinary call.
The two captures may themselves be effectful, and the value returned
by the call may again be a function. The strict lowering evaluates both
operands in order, passing a pure value to the function.

Start with `Call.inferred`, which constructs a scheme instance from
declaration checks and one subtype premise. `Call.projected` and
`Call.measured` use this for fast and measured reads with two semantic
input obligations. For unrestricted resolved clients, `program_iff`
relates the public scheme to the source judgment at each assignment.
An instance for such a client is still required by `program`.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Call

open QualifiedExecution.ProductPackets
open DictionaryParameters
open InfiniteOperationalCorrespondence (Model CoreBinding rowView)
open InfiniteRowHygiene (Included emptyRow joinRow)
open OperationalTyping (Env)
open PartialEvaluation (Good Supplies)
open RecursiveExecution (pureType)
open QualifiedJudgment (Agrees)

abbrev Op := SchemeRow.Key
abbrev Layout := FieldInference.Layout

/-- An arrow is supplied at one external port, the actual argument at
another. The input computation row may be nonempty. -/
structure Types (n : Nat) where
  domain : Computation n
  codomain : Computation n
  receiver : Row n
  actual : Computation n

variable {n : Nat} {Leaf : Type} (t : Types n)

def Types.function : Computation n :=
  (.arrow t.domain.1 t.domain.2 t.codomain.1 t.codomain.2, t.receiver)

def Types.result : Computation n :=
  (t.codomain.1, joinRow t.receiver (joinRow t.actual.2 t.codomain.2))

def Types.accepts : Prop := StructuralBase.Subtype Included t.actual.1 t.domain.1

def Types.assignment : Assignment n Op Bool where
  outer b := if b then t.actual else t.function
  nominal := .var
  visible := fun _ => false
  output := fun _ => .var 0
  row := fun _ => emptyRow

def context (n : Nat) : RecursiveExecution.Ctx n Op (Nat ⊕ Bool) :=
  [.mono (.var (.inr false)), .mono (.var (.inr true))]

def captures (a b : Layout) : List Layout := [.arrow a b, a]

def client (n : Nat) (Leaf : Type) : QualifiedExecution.Source n Op (Data Leaf) :=
  ⟨[], .finish (.last (.app (.var 0) (.var 1)))⟩

def Types.bindings : List (CoreBinding n Op) := [.mono t.function, .mono t.actual]

private theorem reflexive (c : Computation n) : Inference.Comp.le (Model n Op) c c :=
  ⟨.refl _, fun _ => id⟩

/-- This is the erased strict lowering. There is no inclusion of the
argument's effects in the function's input row. Only the pure value
passes to the body and the caller pays the argument's effects. -/
theorem strict (h : t.accepts) (api : OperationPackets.Interface n Op (Data Leaf)) :
    OperationPackets.Typing api t.bindings
      (.letE (.var 0) (.letE (.var 2) (.app (.var 1) (.var 0)))) t.result := by
  refine .letComputed (a := t.function)
    (b := (t.codomain.1, joinRow t.actual.2 t.codomain.2))
    (.var rfl (.mono (reflexive t.function))) ?_ (reflexive _)
  refine .letComputed (a := t.actual) (b := t.codomain)
    (.var rfl (.mono (reflexive t.actual))) ?_ (reflexive _)
  refine RecursiveEffects.Typing.app (m := Model n Op) (a := t.domain) (b := t.codomain)
    (ef := emptyRow) ?_ ?_ ?_
  · exact .var rfl (.mono (reflexive (pureType t.function.1)))
  · exact .var rfl (.mono ⟨h, fun _ h => False.elim h⟩)
  · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩

variable (sig : Signature Op Bool) (tag : Leaf → Inference.Base)
    (δ : Decls n Op (Data Leaf))

private theorem related :
    Agrees δ t.assignment (protocol tag sig) t.assignment.nominal (context n) t.bindings :=
  ((RecursiveEffects.EnvRel.nil (Model n Op) (rowView n Op)
    ((protocol tag sig).eval t.assignment.outer).ops
    (assign δ t.assignment t.assignment.nominal ∘ Sum.inr)).mono
    (.var (.inr true))).mono (.var (.inr false))

/-- No companion declarations are inserted into this two-slot client.
The library still has to admit layouts even for unused definitions. -/
structure Ready : Prop where
  valid : ValidDecls δ
  unique : RecursiveJudgment.UniqueNames δ.core
  members : δ.core.members = []
  library : QualifiedJudgment.Library δ
    (QualifiedJudgment.support (methodFrame sig [] tag))

variable (a b : Layout)

private theorem judgment (h : t.accepts) (d : Ready sig tag δ) :
    QualifiedJudgment.Typing δ t.assignment ((protocol tag sig).eval t.assignment.outer)
      (QualifiedJudgment.support (methodFrame sig [] tag)) (fun _ => [])
      (conversion sig [] 0) (captures a b) t.bindings (client n Leaf) b t.result := by
  refine ⟨d.library, ?_, .finish ⟨d.unique, .last (.app (.var 0) (.var 1)),
    .last (.app (.var 0) (.var 1)), _, ?_, rfl,
    .last (.app (.var .here) (.var (.there .here))), ?_⟩⟩
  · intro g reach
    suffices False by contradiction
    induction reach with
    | root q m => cases m
    | child _ _ ih => exact ih
  · rw [d.members]; exact .done rfl
  · exact strict t h _

theorem inferred (h : t.accepts) (d : Ready sig tag δ) (cut : Nat) :
    ∃ out scheme, Assurance.build δ sig [] tag cut (captures a b) (context n) (client n Leaf) =
      some (out, scheme) ∧ out.client.layout = b ∧
      QualifiedExecution.Instance δ scheme t.assignment t.result := by
  have raw := (QualifiedJudgment.inferWith_iff_at (helpers := fun _ => [])
    (frame := methodFrame sig [] tag) d.valid (related t sig tag δ)
    (fun _ => RecursiveEffects.EnvRel.nil _ _ _ _)).mpr (judgment t sig tag δ a b h d)
  obtain ⟨out, ok, layout, typed⟩ := raw
  change compile sig [] tag δ (captures a b) (context n) (client n Leaf) = some out at ok
  refine ⟨out, QualifiedSession.publish cut δ
    (QualifiedExecution.scheme δ (captures a b) out), ?_, layout, ?_⟩
  · rw [Assurance.algorithm, ok]; rfl
  · exact (QualifiedSession.instance_iff cut _ _ _ _).mpr typed

abbrev Eval (n : Nat) (Leaf : Type) (a : Layout) :=
  PartialEvaluation.Result n Op (Data Leaf) a.shape

variable (f : Eval n Leaf (.arrow a b)) (x : Eval n Leaf a)

def environment : Registers n Op Leaf (captures a b) :=
  Env.cons f (Env.cons x Env.nil)

def Types.GoodInputs : Prop :=
  let api := (protocol tag sig).eval t.assignment.outer
  Good api t.function f ∧ Good api t.actual x

theorem supplied (args : t.GoodInputs sig tag a b f x) :
    QualifiedExecution.EnvRel δ (protocol tag sig) (captures a b) (context n) t.assignment
      (environment a b f x) := by
  have nil : Supplies ((protocol tag sig).eval t.assignment.outer) [] Env.nil := by
    intro _ v; cases v
  exact ⟨_, related t sig tag δ, Supplies.mono (Supplies.mono nil _ _ args.2) _ _ args.1⟩

def Types.Runs (cut : Nat) : Prop :=
  ∃ out scheme, Assurance.build δ sig [] tag cut (captures a b) (context n) (client n Leaf) =
    some (out, scheme) ∧ out.client.layout = b ∧
    QualifiedExecution.Instance δ scheme t.assignment t.result ∧
    Assurance.SafePrefix δ sig [] tag (captures a b) (context n) (client n Leaf)
      out t.assignment (environment a b f x) t.result ∧
    ∃ seq, Assurance.Observations δ sig [] tag (captures a b) out t.assignment
      (environment a b f x) t.result seq

/-- The input obligations concern individual computations, never the
result of the call. The conclusion quantifies over all fuel, observation
depths, sharing roots and allowed replies, exactly as in §6. -/
theorem executed (h : t.accepts) (d : Ready sig tag δ)
    (args : t.GoodInputs sig tag a b f x) (cut : Nat) : t.Runs sig tag δ a b f x cut := by
  obtain ⟨out, scheme, built, layout, typed⟩ := inferred t sig tag δ a b h d cut
  exact ⟨out, scheme, built, layout, typed,
    Assurance.optimized_observations d.valid built typed (supplied t sig tag δ a b f x args)⟩

/-- A direct value has no evaluation effects. A supplied computation
can also be read as the codomain of a provider. The result row then
comes from that very arrow, independently of the argument's type. -/
inductive Pick where
  | value (k : Key)
  | returned (k : Key)

namespace Pick

def key : Pick → Key
  | .value k | .returned k => k

def select : Pick → Value n → Option (Computation n)
  | .value _, v => some (pureType v)
  | .returned _, .arrow _ _ y ey => some (y,ey)
  | _, _ => none

def read (p : Pick) (fetch : Key → Option (Value n)) :=
  (fetch p.key).bind p.select

def SuppliesAt (p : Pick) (g : Boundary) (ρ : Parameters n) (c : Computation n) : Prop :=
  match p with
  | .value k => g.At ρ k c.1 ∧ c.2 = emptyRow
  | .returned k => ∃ u eu, g.At ρ k (.arrow u eu c.1 c.2)

variable {p : Pick} {g : Boundary} {ρ : Parameters n} {fetch : Key → Option (Value n)}

theorem read_iff (faithful : ∀ v, fetch p.key = some v ↔ g.At ρ p.key v) (c : Computation n) :
    p.read fetch = some c ↔ p.SuppliesAt g ρ c := by
  rw [read, Option.bind_eq_some_iff]
  simp only [faithful]
  cases p with
  | value k =>
    exact ⟨fun ⟨v, proof, eq⟩ => by cases eq; exact ⟨proof,rfl⟩,
      fun h => ⟨_,h.1,by simp [select, pureType, ← h.2]⟩⟩
  | returned k =>
    constructor
    · rintro ⟨v, proof, eq⟩
      cases v <;> try contradiction
      cases eq
      exact ⟨_,_,proof⟩
    · rintro ⟨u, eu, proof⟩
      exact ⟨_, proof, rfl⟩

theorem fast {order : List Key} (ok : g.Valid order) (mem : p.key ∈ order)
    (c : Computation n) :
    p.read (g.project ρ order) = some c ↔ p.SuppliesAt g ρ c :=
  read_iff (fun _ => Boundary.project_iff ρ ok mem) _

end Pick

/-- Keep both rows of the function and the separate effects of the
receiver and actual argument. No row is inferred from a value tag. -/
def collect (fn arg : Pick) (fetch : Key → Option (Value n)) : Option (Types n) := do
  let (.arrow x ex y ey, ef) ← fn.read fetch | none
  return ⟨(x,ex), (y,ey), ef, ← arg.read fetch⟩

theorem collect_iff (fn arg : Pick) (fetch : Key → Option (Value n)) :
    collect fn arg fetch = some t ↔
    fn.read fetch = some t.function ∧ arg.read fetch = some t.actual := by
  constructor
  · intro h
    unfold collect at h
    obtain ⟨⟨f,ef⟩,got,rest⟩ := Option.bind_eq_some_iff.mp h
    cases f <;> try contradiction
    obtain ⟨x,found,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨got,found⟩
  · rintro ⟨hf,hx⟩
    cases t
    simp [collect, hf, hx, Types.function]

variable {fn arg : Pick} {g : Boundary} {ρ : Parameters n} {order : List Key}

theorem collect_fast (ok : g.Valid order) (fmem : fn.key ∈ order) (xmem : arg.key ∈ order) :
    collect fn arg (g.project ρ order) = some t ↔
    fn.SuppliesAt g ρ t.function ∧ arg.SuppliesAt g ρ t.actual := by
  rw [collect_iff, Pick.fast ok fmem, Pick.fast ok xmem]

theorem collect_measured {values rows : Trace} {seeds : Array Region.Lower} {shape : Base}
    {samples : List Replay.Sample} {s : Replay.Sample} {ft xt : Ty}
    (ok : Replay.check values seeds rows shape samples) (sample : s ∈ samples)
    (fnAt : (fn.key,ft) ∈ s.results) (argAt : (arg.key,xt) ∈ s.results) :
    let d := Boundary.measured s values rows seeds shape
    collect fn arg (d.project ρ s.keys) = some t ↔
      fn.SuppliesAt d ρ t.function ∧ arg.SuppliesAt d ρ t.actual := by
  intro d
  rw [collect_iff]
  apply and_congr
  · apply Pick.read_iff
    intro v
    have h := Boundary.measured_iff ρ (v := v) ok sample fnAt
    exact (congrArg (· = some v) h.2).to_iff.trans h.1
  · apply Pick.read_iff
    intro v
    have h := Boundary.measured_iff ρ (v := v) ok sample argAt
    exact (congrArg (· = some v) h.2).to_iff.trans h.1

/-- A successful fast read suffices for the strict client. The two
original judgments in the conclusion identify precisely which captured
computations the inferred scheme and the execution are talking about. -/
theorem projected (ok : g.Valid order) (fmem : fn.key ∈ order) (xmem : arg.key ∈ order)
    (got : collect fn arg (g.project ρ order) = some t)
    (sub : t.accepts) (d : Ready sig tag δ)
    (args : t.GoodInputs sig tag a b f x) (cut : Nat) :
    fn.SuppliesAt g ρ t.function ∧ arg.SuppliesAt g ρ t.actual ∧
    t.Runs sig tag δ a b f x cut := by
  have both := (collect_fast t ok fmem xmem).mp got
  exact ⟨both.1, both.2, executed t sig tag δ a b f x sub d args cut⟩

/-- Read the *measured types* themselves. No graph-wide seed registration
or postorder hypothesis is required and the possibly expensive fast
algorithm need not be evaluated by the kernel. -/
theorem measured {values rows : Trace} {seeds : Array Region.Lower} {shape : Base}
    {samples : List Replay.Sample} {s : Replay.Sample} {ft xt : Ty}
    (ok : Replay.check values seeds rows shape samples) (sample : s ∈ samples)
    (fnAt : (fn.key,ft) ∈ s.results) (argAt : (arg.key,xt) ∈ s.results)
    (readFn : (decode ρ ft).bind fn.select = some t.function)
    (readArg : (decode ρ xt).bind arg.select = some t.actual)
    (sub : t.accepts) (d : Ready sig tag δ)
    (args : t.GoodInputs sig tag a b f x) (cut : Nat) :
    let bdy := Boundary.measured s values rows seeds shape
    collect fn arg (bdy.project ρ s.keys) = some t ∧
    fn.SuppliesAt bdy ρ t.function ∧ arg.SuppliesAt bdy ρ t.actual ∧
    t.Runs sig tag δ a b f x cut := by
  intro bdy
  have both : collect fn arg (bdy.project ρ s.keys) = some t := by
    rw [collect_iff, Pick.read, Pick.read,
      (Boundary.measured_iff ρ (v := t.function.1) ok sample fnAt).2,
      (Boundary.measured_iff ρ (v := t.actual.1) ok sample argAt).2]
    exact ⟨readFn, readArg⟩
  have pair := (collect_measured t ok sample fnAt argAt).mp both
  exact ⟨both, pair.1, pair.2, executed t sig tag δ a b f x sub d args cut⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core.Call

namespace Yulang.UnifiedInference.SccProjection.Structural.Core

open DictionaryParameters
open QualifiedExecution.ProductPackets
open Call (Op Pick)

/-- One structural output. A different external capture may refer to a
different boundary, order and parameter environment. -/
structure Port (n : Nat) where
  boundary : Boundary
  order : List Key
  params : Parameters n
  pick : Pick

namespace Port

variable {n : Nat} (p : Port n)

def valid : Prop := p.boundary.Valid p.order ∧ p.pick.key ∈ p.order

def reference := p.pick.SuppliesAt p.boundary p.params

def read := p.pick.read (p.boundary.project p.params p.order)

theorem exact (h : p.valid) (c : Computation n) :
    p.read = some c ↔ p.reference c :=
  Pick.fast h.1 h.2 _

end Port

variable {n : Nat} {α Leaf : Type}
  {δ : Decls n Op (Data Leaf)} {sig : Signature Op α} {keys : List Op}
  {tag : Leaf → Inference.Base} {Γ : List FieldInference.Layout}
  {ctx : RecursiveExecution.Ctx n Op (Nat ⊕ α)} {src : QualifiedExecution.Source n Op (Data Leaf)}
  {env : Registers n Op Leaf Γ} {cut : Nat} {l : FieldInference.Layout}
  (ports : α → Port n) (answer : Port n) (σ : Assignment n Op α)

/-- Each test covers all external slots and the public result.
The caller fixes the dictionary fields. The structural selections can
fail, as can inference. Missing slots have no default types. -/
theorem program_iff (c : Computation n) (ok : ∀ i, (ports i).valid) (done : answer.valid)
    (valid : ValidDecls δ)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    ((∀ i, (ports i).read = some (σ.outer i)) ∧ answer.read = some c ∧
      ∃ out s, Assurance.build δ sig keys tag cut Γ ctx src = some (out,s) ∧
        out.client.layout = l ∧ QualifiedExecution.Instance δ s σ c) ↔
    (∀ i, (ports i).reference (σ.outer i)) ∧ answer.reference c ∧
      Assurance.Judgment δ sig keys tag Γ ctx src σ env l c := by
  simp only [fun i => (ports i).exact (ok i), answer.exact done]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact Assurance.optimized_iff valid inputs

/-- Arbitrary recursive clients still need an instance. That instance and
the protocol see the same computed external types. The original graph
judgments cover every slot and the answer. -/
theorem program {c : Computation n}
    {out : QualifiedExecution.Artifact δ (layouts sig keys Γ) α}
    {s : QualifiedExecution.Scheme n Op α}
    (ok : ∀ i, (ports i).valid) (done : answer.valid)
    (read : ∀ i, (ports i).read = some (σ.outer i)) (result : answer.read = some c)
    (valid : ValidDecls δ) (built : Assurance.build δ sig keys tag cut Γ ctx src = some (out,s))
    (typed : QualifiedExecution.Instance δ s σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    (∀ i, (ports i).reference (σ.outer i)) ∧ answer.reference c ∧
    Assurance.SafePrefix δ sig keys tag Γ ctx src out σ env c ∧
    ∃ seq, Assurance.Observations δ sig keys tag Γ out σ env c seq :=
  ⟨fun i => ((ports i).exact (ok i) _).mp (read i), (answer.exact done c).mp result,
    Assurance.optimized_observations valid built typed inputs⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core
