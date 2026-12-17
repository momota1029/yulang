import Yulang.Assured
import Yulang.WindowArrowReceiver

/-!
# Calling a packed receiver on a value actually produced by §6

`assured` has the four hypotheses of Certified.sound. It covers every
value exposed along legal exchanges, including after calling functions
in replies and packets. The trace and address table remain *static*
parameters of a use. See `CheckedCall` for the link obligations at a
use. The dynamic membership of the operand and the behavior of the
possibly recursive target are both conclusions.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image.Receiver

open Fresh (Base)
open Certified (Declarations Context Expr Env Output Prefix)
open DispatchChain (Trace Words ValidTrace Required arity)
open DispatchChain.Machine (pops)
open DictionaryParameters (Assignment ValidDecls)
open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreComp)
open Session (Client)

variable {n : Nat} {Key α ι : Type} [DecidableEq Key]

omit [DecidableEq Key] in
/-- Commutation at the method entry point, even for unvalidated
packed words. Missing keys stay missing. The low-level machine consumes
the Word directly and NumericDispatch.use consumes its scalar. -/
theorem use_eq (R : Runtime n Key) (methods : Base → Nat) (words : Words)
    (sites : List Nat) (v : Fresh.Interval.UnionFlow.Value) :
    (launch R methods words sites (.leaf (Scalar.word v))).map State.read =
      NumericDispatch.use words sites v (fun b u =>
        ArrowPackets.call (machine R.lib) (.external (address (methods b)))
          (.value (.leaf (Scalar.word u)))) := by
  rw [launch,NumericDispatch.use]
  cases NumericDispatch.selected words sites with
  | none => rfl
  | some b =>
    simp only [Option.map_some,read_invoke,reference,NumericDispatch.same]

structure CheckedCall (R : Runtime n Key) (S : Signatures α)
    (ρ : α → CoreComp n Key) (api : Interface n Key Word)
    (cap : ι → Base) (cs : Trace ι) (sites : List Nat) (words : Words)
    (methods : Base → Nat) (v : Item n Key Word) : Prop where
  choice : Execution R methods cap cs sites words v
  called : ∀ b, Required cap cs sites b → Entry R methods S ρ b →
    ∃ initial, launch R methods words sites v = some initial ∧
      SafeState R api (codomain S ρ (methods b)) initial ∧
      ∀ depth, Prefix R api depth (codomain S ρ (methods b)) initial

variable {R : Runtime n Key} {S : Signatures α}
    {ρ : α → CoreComp n Key} {api : Interface n Key Word}
    {c d : CoreComp n Key} {s t : State n Key Word}

theorem calls (bodies : Checked S ρ R.lib api) (safe : SafeState R api c s)
    (path : Uses R api c s d t) (extra : Nat) (v : Item n Key Word)
    (done : drive R extra t = .done v)
    (cap : ι → Base) (cs : Trace ι) (sites : List Nat) (methods : Base → Nat)
    (valid : ValidTrace cs) (inside : ∀ i ∈ sites, i < arity cs)
    (cover : Covered cap cs sites d.1) :
    (∃ k words, k ≤ pops cs ∧ DispatchChain.Machine.Execution cap cs k words) ∧
    ∀ k words, DispatchChain.Machine.Execution cap cs k words →
      k ≤ pops cs ∧ CheckedCall R S ρ api cap cs sites words methods v := by
  have observed := (safe.future d t path).2 extra
  rw [done,Progress] at observed
  obtain ⟨w,rfl,actual⟩ := cover.actual (observed 0)
  refine ⟨(NumericDispatch.execution cap valid inside).1,?_⟩
  intro k words ran
  have eq := execution R methods valid inside ran actual
  refine ⟨(DispatchChain.Machine.sound valid ran).1,eq,?_⟩
  intro b required entry
  obtain ⟨_,target,_,_,launched,_,_,typed⟩ := eq.found b required
  have ok := typed bodies entry
  exact ⟨target,launched,ok,Certified.safe_prefix ok⟩

/-- Simultaneous validity of the original prefixes and all downstream
calls. No trace execution or host input is postulated for the compiler.
The connection between a receiver type and trace positions is tested
where a trace is used. -/
structure Guarantee (Δ : Declarations n Key α) (Γ : Context n Key α) (e : Expr n Key)
    (I : Output n Key α) (σ : Assignment n Key α) (env : Env n Key)
    (c : CoreComp n Key) : Prop where
  launch : ∃ first, Certified.run Δ I.code σ env = some first ∧
    Certified.referenceRun Δ Γ e σ env = some first.read ∧
    (∀ depth, Prefix I.code.runtime (Δ.protocol.eval σ.outer) depth c first) ∧
    ∀ d t, Uses I.code.runtime (Δ.protocol.eval σ.outer) c first d t →
      ∀ extra v, drive I.code.runtime extra t = .done v →
      ∀ {ι : Type} (cap : ι → Base) (cs : Trace ι) (sites : List Nat) (methods : Base → Nat),
      ValidTrace cs → (∀ i ∈ sites, i < arity cs) → Covered cap cs sites d.1 →
        (∃ k words, k ≤ pops cs ∧ DispatchChain.Machine.Execution cap cs k words) ∧
        ∀ k words, DispatchChain.Machine.Execution cap cs k words →
          k ≤ pops cs ∧ CheckedCall I.code.runtime Δ.signatures σ.outer (Δ.protocol.eval σ.outer)
            cap cs sites words methods v

variable {Δ : Declarations n Key α} {Γ : Context n Key α}
    {e : Expr n Key} {I : Output n Key α} {σ : Assignment n Key α} {env : Env n Key}
    {left right : List (Client n Key Word α)} {cut : Nat}

theorem assured
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (inst : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    Guarantee Δ Γ e I σ env c := by
  have spec := (Certified.equivalent left right Δ Γ e cut).2 σ c
  have inferred := spec.mp ⟨I,ok,inst⟩
  have checked : Checked Δ.signatures σ.outer I.code.runtime.lib (Δ.protocol.eval σ.outer) := by
    rw [Certified.planned Δ Γ e left right ok]
    exact ((Certified.reference_cases Δ Γ e σ c).mp inferred).1
  have reference := Certified.reference_sound valid inferred given
  obtain ⟨first,launched,linked,safe⟩ := Certified.implement ok reference
  refine ⟨first,launched,linked,Certified.safe_prefix safe,?_⟩
  intro d t path extra v done ι cap cs sites methods
  exact calls checked safe path extra v done cap cs sites methods

theorem closed
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ [] e left right cut = some I)
    (inst : Certified.Instance Δ σ I.scheme c) :
    Guarantee Δ [] e I σ [] c :=
  assured valid ok inst (Certified.empty Δ σ)

end Yulang.UnifiedInference.ArrowPackets.Windows.Image.Receiver
