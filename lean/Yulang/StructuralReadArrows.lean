import Yulang.StructuralReadExecution
import Yulang.ArrowAssurance

/-!
Read structural outputs as computations of the signed machine with
higher-order operation packets. A machine supplies its representation
tags. No assumption relates one tag to another, or requires an object
of each tag. In particular no conversion is performed by these proofs.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.SignedArrows

open ArrowPackets
open OperationPackets (Interface Protocol)
open Region (Lower)
open Call (Op)

variable {n : Nat} {Atom α : Type} (M : Machine n Op Atom) (api : Interface n Op Atom)

private theorem valid_leaf {k : Nat} (below : Test n Op Atom k) (a : Atom) (t : Value n) :
    ArrowPackets.valid M below t (.leaf a) ↔ StructuralBase.Scalar (M.tag a) t := by
  induction t <;>
    simp [ArrowPackets.valid, StructuralBase.Scalar, Object.callable, Object.isRecord, *, eq_comm]

theorem has_leaf (a : Atom) (t : Value n) :
    Has M api t (.leaf a) ↔ StructuralBase.Scalar (M.tag a) t := by
  simp only [Has,Member,valid_leaf]
  exact ⟨fun h => h 0,fun h _ => h⟩

variable (ρ : Parameters n) (vars : List Nat) (lo : Lower)

/-- Both the contributions from the original parameter names and the
downward-closed part are exact, for every atom of the machine. -/
theorem has_output (a : Atom) :
    Has M api (output ρ vars lo) (.leaf a) ↔
      (∃ i ∈ vars, Has M api (ρ i).1 (.leaf a)) ∨ lo.Has (tag (M.tag a)) := by
  simp only [has_leaf,scalar_output]

/-- At a negative port the original parameter and its optional scalar
bound must both accept the representation. -/
theorem has_input (i : Nat) (bound : Option Lower) (a : Atom) :
    Has M api (input ρ i bound) (.leaf a) ↔
      Has M api (ρ i).1 (.leaf a) ∧ ∀ b ∈ bound, b.Has (tag (M.tag a)) := by
  cases bound <;> simp [input, has_leaf, StructuralBase.Scalar, scalar_output]

theorem accepts_leaf (l : Row n) (a : Atom) :
    Typed M api (output ρ [] lo,l) (.value (.leaf a)) ↔ lo.Has (tag (M.tag a)) := by
  have member : Has M api (output ρ [] lo) (.leaf a) ↔ lo.Has (tag (M.tag a)) := by
    simp [has_output]
  constructor
  · intro h
    apply member.mp
    simpa only [ArrowPackets.next] using h.progress
  · intro hit k
    exact Member.value (member.mpr hit k)

/-- A matching scalar can be passed without conversion. The result keeps
its signed row through every finite path of external responses. -/
theorem apply_leaf {l r : Row n} {y : Value n} {v : Object n Op Atom} {a : Atom}
    (fn : Has M api (.arrow (output ρ [] lo) l y r) v) (hit : lo.Has (tag (M.tag a))) :
    ∀ last, Walk M api (call M v (.value (.leaf a))) last → Typed M api (y,r) last :=
  fun _ path => path.preserve (fn.call ((accepts_leaf M api ρ lo l a).mpr hit))

/-- An arrow decoded at a structural boundary keeps both signed rows.
The argument is a value, hence incurs no input effects. -/
theorem apply_input {i : Nat} {bound : Option Lower} {arrow : Effects.Arrow}
    {y : Value n} {v : Object n Op Atom} {a : Atom}
    (fn : Has M api (.arrow (input ρ i bound) (Argument ρ arrow) y (Result ρ arrow.result)) v)
    (atSlot : Has M api (ρ i).1 (.leaf a))
    (accepted : ∀ b ∈ bound, b.Has (tag (M.tag a))) :
    ∀ last, Walk M api (call M v (.value (.leaf a))) last →
      Typed M api (y,Result ρ arrow.result) last := by
  have arg := (has_input M api ρ i bound a).mpr ⟨atSlot,accepted⟩
  exact fun _ path => path.preserve (fn.call fun k => Member.value (arg k))

open DictionaryParameters (Decls Assignment ValidDecls)
open QualifiedJudgment (Bindings Agrees)
open ArrowPackets.Assurance (Source query compile Typing Admits Guarantee)

variable {δ : Decls n Op Atom} {p : Protocol Op Atom α} {src : Source n Op Atom α}
  {bs : Bindings n Op} {cut : Nat} (ports : α → Port n) (answer : Port n)
  (σ : Assignment n Op α)

/-- Match every candidate instance to the original graph judgments
and the source derivation. Neither side needs an execution environment. -/
theorem program_iff (c : Computation n) (cut : Nat) (before after : List (Session.Client n Op Atom α))
    (ok : ∀ i, (ports i).valid) (done : answer.valid) (valid : ValidDecls δ)
    (related : Agrees δ σ p σ.nominal (query src).ctx bs) :
    ((∀ i, (ports i).read = some (σ.outer i)) ∧ answer.read = some c ∧
      Admits δ σ (compile δ M p src cut before after) c) ↔
    (∀ i, (ports i).reference (σ.outer i)) ∧ answer.reference c ∧
      Typing δ M src σ (p.eval σ.outer) bs c := by
  simp only [fun i => (ports i).exact (ok i),answer.exact done]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (ArrowPackets.Assurance.compile_iff cut before after valid related))

variable {before after : List (Session.Call n Op Atom α)}
    {published : QualifiedExecution.Scheme n Op α} {env : Link.Jobs n Op Atom}

/-- Every concrete result selected by a structural port is covered by
the full signed guarantee, including all responses at the same position
in the shared execution batch. -/
theorem program {c : Computation n}
    (ok : ∀ i, (ports i).valid) (done : answer.valid)
    (read : ∀ i, (ports i).read = some (σ.outer i)) (result : answer.read = some c)
    (valid : ValidDecls δ)
    (built : compile δ M p src cut (before.map Session.Call.query) (after.map Session.Call.query) =
      some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Link.Outer δ σ M p σ.nominal (query src).ctx env) :
    (∀ i, (ports i).reference (σ.outer i)) ∧ answer.reference c ∧
    Guarantee δ M p src before after published σ c env :=
  ⟨fun i => ((ports i).exact (ok i) _).mp (read i), (answer.exact done c).mp result,
    ArrowPackets.Assurance.sound valid built typed outer⟩

/-- The measured result, when used as the instance of a client, constrains
each returned leaf on every path, even after higher-order replies. Only
the measured key is needed. The instance and the outer environment are
still checked against the resolved source independently of this read. -/
theorem measured_result {values rows : Trace} {seeds : Array Lower} {shape : Base}
    {samples : List Replay.Sample} {s : Replay.Sample} {k : Key} {r : Row n}
    (ok : Replay.check values seeds rows shape samples) (sample : s ∈ samples)
    (observed : (k,.node (.output vars lo) []) ∈ s.results)
    (allowed : supported lo)
    (valid : ValidDecls δ)
    (built : compile δ M p src cut (before.map Session.Call.query) (after.map Session.Call.query) =
      some published)
    (typed : QualifiedExecution.Instance δ published σ (output ρ vars lo,r))
    (outer : Link.Outer δ σ M p σ.nominal (query src).ctx env) :
    let d := Boundary.measured s values rows seeds shape
    let y := output ρ vars lo
    d.At ρ k y ∧ d.project ρ s.keys k = some y ∧
    ∃ start, ArrowPackets.Assurance.run δ src σ env before after = some start ∧
      ∀ last, Walk M (p.eval σ.outer) start last →
        Typed M (p.eval σ.outer) (y,r) last ∧
        ∀ a, ArrowPackets.next M last = .done (.leaf a) →
          (∃ i ∈ vars, Has M (p.eval σ.outer) (ρ i).1 (.leaf a)) ∨ lo.Has (tag (M.tag a)) := by
  intro d y
  have read : decode ρ (.node (.output vars lo) []) = some y :=
    (decode_iff ρ _ _).mpr (.form .nil (.scalar allowed))
  obtain ⟨exactRead, fast⟩ := Boundary.measured_iff ρ (v := y) ok sample observed
  obtain ⟨start, run, _, safe⟩ := (ArrowPackets.Assurance.sound valid built typed outer).safe
  refine ⟨exactRead.mp read, fast.trans read, start, run, ?_⟩
  intro last path
  have result := (safe last path).1
  refine ⟨result, ?_⟩
  intro a done
  apply (has_output M (p.eval σ.outer) ρ vars lo a).mp
  simpa only [done] using result.progress

end Yulang.UnifiedInference.SccProjection.Structural.Core.SignedArrows
