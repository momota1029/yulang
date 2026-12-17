import Yulang.WindowArrowImageSafety
import Yulang.NumericExecution
import Yulang.StructuralReadCore

/-!
# Exact scalar representations in a code image

The numeric receiver machine uses five scalar tags. Image words have
one more case, unit. Both the static and the value round trips below
are total by reserving none for that case. Widening operates directly
on words. A rational retains its exact value, and binary64 equality
here is storage equality, including zero signs and NaN payloads.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image.Scalar

open Fresh (Base)
open Fresh.Interval.UnionFlow (Value)
open OperationPackets (Interface)
open DispatchRepresentation (bit)
open AssociatedBounds (atom)
open NumericDispatch (fast convert real whole)

def type : Base → Inference.Base
  | .int => .int
  | .bool => .bool
  | .str => .str
  | .rat => .rat
  | .float => .float

def kind : Inference.Base → Option Base
  | .int => some .int
  | .bool => some .bool
  | .str => some .str
  | .rat => some .rat
  | .float => some .float
  | .unit => none

def word : Value → Word
  | .num i => .int i
  | .text s => .str s
  | .bit b => .bool b
  | .rat q => .rat q
  | .float v => .float v

def read : Word → Option Value
  | .int i => some (.num i)
  | .str s => some (.text s)
  | .bool b => some (.bit b)
  | .rat q => some (.rat q)
  | .float v => some (.float v)
  | .unit => none

theorem kind_type (b : Base) : kind (type b) = some b := by cases b <;> rfl

theorem type_kind (b : Inference.Base) : ((kind b).map type).getD .unit = b := by
  cases b <;> rfl

theorem read_word (v : Value) : read (word v) = some v := by cases v <;> rfl

theorem word_read (w : Word) : ((read w).map word).getD .unit = w := by cases w <;> rfl

theorem word_iff {w : Word} {v : Value} : read w = some v ↔ w = word v := by
  refine ⟨fun same => ?_,fun same => same.symm ▸ read_word v⟩
  have eq := word_read w
  rw [same] at eq
  exact eq.symm

theorem tag_word (v : Value) : tag (word v) = type v.kind := by cases v <;> rfl

theorem tag_read (w : Word) : (read w).map Value.kind = kind (tag w) := by cases w <;> rfl

theorem scalar_bit (b : Base) :
    SccProjection.Structural.Core.tag (type b) = .scalar (bit b) := by cases b <;> rfl

theorem below (v : Value) (b : Base) :
    (atom b).Has (SccProjection.Structural.Core.tag (tag (word v))) ↔ v.kind.below b := by
  rw [tag_word,scalar_bit]
  exact DispatchRepresentation.atom_contains _ _

theorem all_bits (bits : Fin (2^64)) :
    ((read (.float (Binary64.ofWord bits))).bind fun
      | .float v => some (Binary64.toWord v)
      | _ => none) = some bits := by
  simp [read]

/-- The same concrete conversion path as the packed evaluator, with
no intermediate Value allocation. Only the three widening cases change
a word. The target is validated by the trace theorem below. -/
def widen : Base → Word → Word
  | .float, .int i => .float (whole i)
  | .float, .rat q => .float (real q.num q.den (Nat.pos_of_ne_zero q.den_nz))
  | .rat, .int i => .rat (Rat.ofInt i)
  | _, w => w

theorem widen_fast (b : Base) (v : Value) :
    widen b (word v) = word (fast b v) := by
  cases b <;> cases v <;> rfl

theorem widen_word (b : Base) (v : Value) :
    widen b (word v) = word (convert b v) := by
  rw [widen_fast,NumericDispatch.same]

theorem read_widen (b : Base) (w : Word) :
    read (widen b w) = (read w).map (convert b) := by
  rw [← funext (NumericDispatch.same b)]
  cases b <;> cases w <;> rfl

theorem representation (b : Base) (w : Word) :
    tag (widen b w) = type b ↔ (atom b).Has (SccProjection.Structural.Core.tag (tag w)) := by
  cases seen : read w with
  | none =>
    have eq := word_read w
    rw [seen] at eq
    subst w
    cases b <;> exact iff_of_false (by intro; contradiction) (by intro; contradiction)
  | some v =>
    rw [word_iff.mp seen,widen_word,tag_word,below]
    refine ⟨fun eq => NumericDispatch.kind_iff.mp ?_,fun ok => congrArg type
      (NumericDispatch.kind_iff.mpr ok)⟩
    exact Option.some.inj (by rw [← kind_type (convert b v).kind,eq,kind_type])

/-- Eliminate an arbitrary chain of admissible intermediate widening
points. The equality covers every bit of a real value. -/
theorem collapse {v : Value} {xs : List Base} {b : Base}
    (ok : NumericDispatch.Increases v.kind xs b) :
    widen b (xs.foldl (fun w t => widen t w) (word v)) = word (convert b v) := by
  have commute (ys : List Base) (u : Value) :
      ys.foldl (fun w t => widen t w) (word u) =
        word (ys.foldl (fun a t => convert t a) u) := by
    induction ys generalizing u with
    | nil => rfl
    | cons a ys ih => rw [List.foldl_cons,List.foldl_cons,widen_word,ih]
  rw [commute,widen_word,(NumericDispatch.collapse ok).1]

theorem read_option (value : Option Value) :
    read ((value.map word).getD .unit) = value := by
  cases value with
  | none => rfl
  | some v => exact read_word v

theorem kind_option (value : Option Base) :
    kind ((value.map type).getD .unit) = value := by
  cases value with
  | none => rfl
  | some b => exact kind_type b

variable {n : Nat} {Key : Type} [DecidableEq Key]
    {lib : Library n Key} {api : Interface n Key Word}

omit [DecidableEq Key] in
theorem exact_type {b : Base} {w : Word} :
    tag w = type b ↔ ∃ v, w = word v ∧ v.kind = b := by
  constructor
  · intro h
    have eq := tag_read w
    rw [h,kind_type] at eq
    obtain ⟨v,seen,same⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨v,word_iff.mp seen,same⟩
  · rintro ⟨v,rfl,rfl⟩
    exact tag_word v

/-- An observer can recover precisely one scalar for every item of
a scalar type, with no assumption about its origin or the runtime. -/
theorem has_iff {b : Base} {item : Item n Key Word} :
    Has (machine lib) api (.base (type b)) item.read ↔
      ∃ v, item = .leaf (word v) ∧ v.kind = b := by
  constructor
  · intro ok
    have seen := ok 0
    rw [Member,valid] at seen
    obtain ⟨w,hit,correct⟩ := seen
    obtain ⟨v,rfl,rfl⟩ := exact_type.mp correct
    cases item <;> rw [Item.read] at hit <;> try contradiction
    cases hit
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨v,rfl,rfl⟩ k
    rw [Member,valid,Item.read]
    exact ⟨_,rfl,tag_word v⟩

theorem typed {b : Base} {w : Word} {row : RecursiveRows.SetRow n Key}
    (eq : tag w = type b) :
    Typed (machine lib) api (.base (type b),row) (Work.value (.leaf w)).read := by
  rw [Work.read,Item.read]
  intro k
  apply Member.value
  erw [Member,valid]
  exact ⟨_,rfl,eq⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image.Scalar
