import Yulang.WindowArrowNumeric
import Yulang.WindowArrowImageTyping

/-!
# Calling an image entry with a packed numeric receiver

The static criterion for choosing a dictionary is Required, with the
whole inferred interval at every admissible assignment. The actual
producer may return a member of a smaller branch. Covered connects
the producer's result type to its trace ports independently of runtime
value, search result, or selected dictionary. No claim that an arbitrary
front end supplied the right ports or method addresses is made here.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image.Receiver

open Fresh (Base)
open Fresh.Interval.UnionFlow (Value)
open DispatchChain (Trace Words ValidTrace Required arity denote)
open AssociatedBounds (Admissible)
open NumericDispatch (selected convert)
open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)
open Scalar (word widen)

variable {n : Nat} {Key ι α : Type} (cap : ι → Base) (cs : Trace ι) (sites : List Nat)

def Possible (a : Inference.Base) : Prop :=
  ∃ ξ, Admissible cap ξ ∧
    ∃ i ∈ sites, denote cap cs i ξ (SccProjection.Structural.Core.tag a)

/-- A type is covered when the trace includes all its possible scalar
representations. Subsumption allows discharging the criterion at an
upper bound, including either side of an intersection. -/
inductive Covered : CoreType n Key → Prop
  | bottom : Covered .bottom
  | base {a : Inference.Base} : Possible cap cs sites a → Covered (.base a)
  | union {a b : CoreType n Key} : Covered a → Covered b → Covered (.union a b)
  | sub {a b : CoreType n Key} : Subtype Included a b → Covered b → Covered a

variable {cap cs sites} {b : Base} {w : Word} {lib : Library n Key}
    {api : Interface n Key Word} {item : Item n Key Word} {t : CoreType n Key}

theorem Possible.admits (actual : Possible cap cs sites (tag w))
    (needed : Required cap cs sites b) : tag (widen b w) = Scalar.type b := by
  obtain ⟨ξ,allowed,hit⟩ := actual
  exact (Scalar.representation _ _).mpr ((needed.2 ξ allowed _).mp hit)

theorem Possible.scalar (actual : Possible cap cs sites (tag w))
    (needed : Required cap cs sites b) :
    ∃ v, w = word v ∧ (convert b v).kind = b := by
  have eq := actual.admits needed
  cases seen : Scalar.read w with
  | none =>
    have old := Scalar.word_read w
    rw [seen] at old
    subst w
    cases b <;> contradiction
  | some v =>
    have value := Scalar.word_iff.mp seen
    rw [value,Scalar.widen_word,Scalar.tag_word] at eq
    exact ⟨v,value,Option.some.inj (by rw [← Scalar.kind_type,eq,Scalar.kind_type])⟩

variable [DecidableEq Key]

theorem Covered.actual {k : Nat} (cover : Covered cap cs sites t)
    (ok : Member (machine lib) api k t item.read) :
    ∃ w, item = .leaf w ∧ Possible cap cs sites (tag w) := by
  induction cover with
  | bottom => rw [Member,valid] at ok; contradiction
  | base seen =>
    rw [Member,valid] at ok
    obtain ⟨w,hit,h⟩ := ok
    cases item <;> rw [Item.read] at hit <;> try contradiction
    cases hit
    cases h
    exact ⟨w,rfl,seen⟩
  | union _ _ l r =>
    rw [Member,valid] at ok
    exact ok.elim l r
  | sub le _ ih => exact ih (ok.widen le)

variable (R : Runtime n Key) (methods : Base → Nat)

/-- A successful lookup enters the checked address with a converted
scalar. No reference value or stack is constructed here. -/
def invokeAt (b : Base) (input : Word) : State n Key Word :=
  ⟨call R (.external (address (methods b))) (.value (.leaf (widen b input))),[]⟩

def launch (words : Words) (ports : List Nat) : Item n Key Word → Option (State n Key Word)
  | .leaf w => (selected words ports).map fun b => invokeAt R methods b w
  | _ => none

/-- The specification chooses by the universal type judgment. The
reference call uses the source conversion on the actual operand. -/
def reference (b : Base) (v : Value) : Job n Key Word :=
  ArrowPackets.call (machine R.lib) (.external (address (methods b)))
    (.value (.leaf (word (convert b v))))

omit [DecidableEq Key] in
theorem read_invoke (b : Base) (v : Value) :
    (invokeAt R methods b (word v)).read = reference R methods b v := by
  rw [invokeAt,read_fresh,call_eq,Work.read,Item.read,Item.read,Scalar.widen_word,reference]

theorem observe (b : Base) (v : Value) (log : Transcript n Key Word) (h : Head n Key Word) :
    Dialogue R log (invokeAt R methods b (word v)) h ↔
      Reference (machine R.lib) log (reference R methods b v) h := by
  rw [dialogue_iff,read_invoke]

/-- The only link condition on the selected entry is static. Its
address is in the image and its receiver admits the selected
representation. The entry can be recursive or issue requests. -/
def Entry (S : Signatures α) (ρ : α → CoreComp n Key) (b : Base) :=
  methods b ∈ slots R.lib ∧
    Subtype Included (.base (Scalar.type b)) (domain S ρ (methods b)).1

variable {R methods} {S : Signatures α} {ρ : α → CoreComp n Key}

theorem safe (checked : Checked S ρ R.lib api) (entry : Entry R methods S ρ b)
    (exact : tag (widen b w) = Scalar.type b) :
    SafeState R api (codomain S ρ (methods b)) (invokeAt R methods b w) := by
  apply safety
  rw [invokeAt,read_fresh,call_eq,Item.read]
  apply Has.call (checked.functions _ entry.1)
  exact fun k => (Scalar.typed (row := (domain S ρ (methods b)).2) exact k).widen
    ⟨entry.2,fun _ h => h⟩

/-- Independent of inference success. Includes missing methods,
malformed calls, diagnostics and unbounded exchanges of packets at
every finite transcript. -/
theorem observations {k : Nat} {words : Words}
    (valid : ValidTrace cs) (inside : ∀ i ∈ sites, i < arity cs)
    (exec : DispatchChain.Machine.Execution cap cs k words)
    {v : Value} (log : Transcript n Key Word) (h : Head n Key Word) :
    (∃ s, launch R methods words sites (.leaf (word v)) = some s ∧ Dialogue R log s h) ↔
      ∃ b, Required cap cs sites b ∧
        Reference (machine R.lib) log (reference R methods b v) h := by
  have spec : ∀ a, selected words sites = some a ↔ Required cap cs sites a :=
    DispatchChain.Machine.exact_iff valid exec inside
  simp only [launch,← spec,← observe]
  cases selected words sites <;> simp

structure Execution (R : Runtime n Key) (methods : Base → Nat)
    (cap : ι → Base) (cs : Trace ι) (sites : List Nat) (words : Words)
    (item : Item n Key Word) : Prop where
  missing : launch R methods words sites item = none ↔ ∀ b, ¬ Required cap cs sites b
  exact : ∀ b, selected words sites = some b ↔ Required cap cs sites b
  found : ∀ b, Required cap cs sites b →
    ∃ v s, item = .leaf (word v) ∧ (convert b v).kind = b ∧
      launch R methods words sites item = some s ∧ s.read = reference R methods b v ∧
      (∀ log h, Dialogue R log s h ↔
        Reference (machine R.lib) log (reference R methods b v) h) ∧
      ∀ {β : Type} {S : Signatures β} {ρ : β → CoreComp n Key}
        {api : Interface n Key Word},
        Checked S ρ R.lib api → Entry R methods S ρ b →
          SafeState R api (codomain S ρ (methods b)) s

theorem execution {steps : Nat} {words : Words} (R : Runtime n Key) (methods : Base → Nat)
    (valid : ValidTrace cs) (inside : ∀ i ∈ sites, i < arity cs)
    (exec : DispatchChain.Machine.Execution cap cs steps words)
    (actual : Possible cap cs sites (tag w)) :
    Execution R methods cap cs sites words (.leaf w) := by
  obtain ⟨_,exact,miss,_⟩ := (NumericDispatch.execution cap valid inside).2 _ _ exec
  refine ⟨?_,exact,?_⟩
  · rw [launch,← miss]
    simp
  intro b required
  obtain ⟨v,rfl,kind⟩ := actual.scalar required
  refine ⟨v,invokeAt R methods b (word v),rfl,kind,?_,read_invoke _ _ _ _,
    observe _ _ _ _,?_⟩
  · rw [launch,(exact b).mpr required]
    rfl
  · intro β S ρ api checked entry
    exact safe checked entry (actual.admits required)

open SccProjection.Structural hiding Base

private theorem cover_join {xs : List (Core.Value n)}
    (each : ∀ x ∈ xs, Covered cap cs sites x) :
    Covered cap cs sites (Core.join xs) := by
  induction xs with
  | nil => exact .bottom
  | cons x xs ih =>
    cases xs with
    | nil => exact each _ (.head _)
    | cons y ys =>
      exact .union (each _ (.head _)) (ih (fun _ mem => each _ (.tail _ mem)))

/-- The structural reader's union of tags and arbitrary contributions
from type parameters can discharge coverage directly. The argument
about each part mentions only static types and trace ports. -/
theorem cover_output (params : Core.Parameters n) (vars : List Nat)
    (lo : SccProjection.Region.Lower)
    (inherited : ∀ i ∈ vars, Covered cap cs sites (params i).1)
    (localTags : ∀ a, lo.Has (Core.tag a) → Possible cap cs sites a) :
    Covered cap cs sites (Core.output params vars lo) := by
  unfold Core.output
  apply cover_join
  intro x mem
  rcases List.mem_append.mp mem with param | fixed
  · obtain ⟨i,seen,rfl⟩ := List.mem_map.mp param
    exact inherited i seen
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp fixed
    apply Covered.base
    apply localTags
    rw [← Core.base_le_output params]
    exact ((Core.join_le _ _).mp (.refl _)) _ (List.mem_append_right _ fixed)

theorem cover_required {u : Core.Value n} (params : Core.Parameters n)
    (needed : Required cap cs sites b)
    (included : Subtype Included u (Core.output params [] (AssociatedBounds.atom b))) :
    Covered cap cs sites u := by
  refine .sub included (cover_output _ _ _ (by simp) ?_)
  intro a hit
  have ok : Admissible cap cap := fun i => Fresh.Base.refl (cap i)
  exact ⟨cap,ok,(needed.2 cap ok _).mpr hit⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image.Receiver
