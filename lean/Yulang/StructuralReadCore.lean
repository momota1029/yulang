import Yulang.StructuralReadReplay
import Yulang.OperationPackets

/-!
A partial interpretation of the **value and row components** of a signed
read in the resolved execution core. A parameter supplies a value type and
an arbitrary, possibly infinite, row of signed occurrences. Both components
are indexed by original names. No choice of type per graph vertex is needed.

This projection is for the unplanned row atoms in StructuralRead. It does
not enforce grants, reconstruct conditional activation, or justify erasing
a calling convention. In particular the open computation supplied at a slot
must already describe the intended side of the boundary. The positional
payload of a closed product follows the field order of the layout. Other
product forms, list, nominal and packed types, families, ranges and bits 5–7 have no translation here.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core

open Directed (raw Capturable)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)
open RowInference (RowExpr)
open Region (Lower)

abbrev Value (n : Nat) := CoreType n SchemeRow.Key
abbrev Row (n : Nat) := SetRow n SchemeRow.Key
abbrev Computation (n : Nat) := CoreComp n SchemeRow.Key
abbrev Parameters (n : Nat) := Nat → Computation n

variable {n : Nat} (ρ : Parameters n)

/- The occurrence judgment is independent of syntax for row constraints.
A return can remove a raw request. Outstanding protection or release debt
prevents subtraction, even when the same key is listed. -/
def Argument (a : Effects.Arrow) : Row n := fun o =>
  ∃ p ∈ a.arguments, (ρ p.1).2 o

def Result : Effects.Result → Row n
  | .imported i _ _ => (ρ i).2
  | .emitted rs ops => fun o =>
      (∃ k ∈ ops, o = raw k) ∨
      ∃ r ∈ rs, (ρ r.1).2 o ∧ (r.2.1 = true ∨ ¬ Capturable r.2.2 o)

abbrev Expr (n : Nat) := RowExpr SchemeRow.Key (Fin n) Nat

private def combine {α : Type} (f : α → Expr n) (xs : List α) : Expr n :=
  xs.foldr (fun x r => .union (f x) r) .empty

def domain (a : Effects.Arrow) : Expr n := combine (fun p => .var p.1) a.arguments

def range : Effects.Result → Expr n
  | .imported i _ _ => .var i
  | .emitted rs ops => .union (combine .head ops) (combine
      (fun r => if r.2.1 then .var r.1 else .residual r.2.2 (.var r.1)) rs)

def eval (e : Expr n) : Row n :=
  e.eval (RecursiveRows.algebra n SchemeRow.Key) (fun i => (ρ i).2)

private theorem eval_combine {α : Type} (f : α → Expr n) (xs : List α) (o) :
    eval ρ (combine f xs) o ↔ ∃ x ∈ xs, eval ρ (f x) o := by
  induction xs with
  | nil => simp [eval, combine, RowExpr.eval, RecursiveRows.algebra]
  | cons x xs ih =>
    change (eval ρ (f x) o ∨ eval ρ (combine f xs) o) ↔ _
    simp [ih]

theorem domain_eq (a : Effects.Arrow) : eval ρ (domain a) = Argument ρ a :=
  funext fun o => propext (eval_combine ρ _ _ o)

theorem range_eq (r : Effects.Result) : eval ρ (range r) = Result ρ r := by
  cases r with
  | imported => rfl
  | emitted rs ops =>
    funext o
    apply propext
    change (eval ρ (combine .head ops) o ∨ eval ρ (combine _ rs) o) ↔ _
    rw [eval_combine, eval_combine]
    apply or_congr Iff.rfl
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    cases x.2.1 <;> simp [eval, RowExpr.eval, RecursiveRows.algebra]

/-- A single call erases a handled occurrence at zero balance only.
Any positive credit or negative debt survives at exactly the same weight. -/
theorem call_iff (i : Nat) (ks : List SchemeRow.Key) (o : Directed.Occurrence n SchemeRow.Key) :
    eval ρ (range (.emitted [(i,false,ks)] [])) o ↔
    (ρ i).2 o ∧ (o.key ∉ ks ∨ ∃ c, o.weights c ≠ 0) := by
  rw [range_eq]
  simp [Result, Capturable]
  grind

/- Unions are formed without introducing a synthetic bottom in a
singleton. The criterion for any upper bound mentions only the original
alternatives. -/
def join : List (Value n) → Value n
  | [] => .bottom
  | [v] => v
  | v :: w :: ws => .union v (join (w :: ws))

theorem join_le (xs : List (Value n)) (u : Value n) :
    Subtype Included (join xs) u ↔ ∀ x ∈ xs, Subtype Included x u := by
  induction xs with
  | nil => exact ⟨by simp, fun _ => .bottom _⟩
  | cons x xs ih =>
    cases xs with
    | nil => simp [join]
    | cons y ys => rw [join, StructuralBase.union_is_join, ih]; simp

/-- Bits 0..4 are Int, Bool, Str, Rat and Float. Unit is a separate flag.
Numeric alternatives use the downward-closed mask. Individual representation
tags in the structural core remain distinct. -/
def supported (lo : Lower) : Bool := !lo.range && lo.scalars.toNat < 32

private def bits (lo : Lower) : List Inference.Base :=
  ([.int, .bool, .str, .rat, .float, .unit] : List Inference.Base).filter fun b =>
    match b with
    | .int => (Lower.downward lo.scalars).getLsbD 0
    | .bool => (Lower.downward lo.scalars).getLsbD 1
    | .str => (Lower.downward lo.scalars).getLsbD 2
    | .rat => (Lower.downward lo.scalars).getLsbD 3
    | .float => (Lower.downward lo.scalars).getLsbD 4
    | .unit => lo.unit

def tag : Inference.Base → Lower.Tag
  | .int => .scalar 0
  | .bool => .scalar 1
  | .str => .scalar 2
  | .rat => .scalar 3
  | .float => .scalar 4
  | .unit => .unit

private theorem bits_mem (lo : Lower) (b : Inference.Base) :
    b ∈ bits lo ↔ lo.Has (tag b) := by
  cases b <;> simp [bits, Lower.Has, tag]

def output (vars : List Nat) (lo : Lower) : Value n :=
  join (vars.map (fun i => (ρ i).1) ++ (bits lo).map .base)

theorem output_le (vars : List Nat) (lo : Lower) (u : Value n) :
    Subtype Included (output ρ vars lo) u ↔
    (∀ i ∈ vars, Subtype Included (ρ i).1 u) ∧
    (∀ b, lo.Has (tag b) → Subtype Included (.base b) u) := by
  rw [output, join_le, List.forall_mem_append]
  simp [bits_mem lo]

private theorem representable : ∀ b : BitVec 8, b.toNat < 32 ↔
    (Lower.downward b).getLsbD 5 = false ∧
    (Lower.downward b).getLsbD 6 = false ∧
    (Lower.downward b).getLsbD 7 = false := by decide +kernel

/-- The partial decoder succeeds precisely when no alternative would
be lost. This includes noncanonical numeric masks and the unit flag. -/
theorem supported_iff (lo : Lower) :
    supported lo ↔ ∀ t, lo.Has t → ∃ b, tag b = t := by
  simp only [supported, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, representable]
  constructor
  · rintro ⟨notRange,off5,off6,off7⟩ t present
    cases t with
    | range => simp [Lower.Has,notRange] at present
    | unit => exact ⟨.unit,rfl⟩
    | scalar i =>
      have small : i < 5 := by
        rw [Lower.Has] at present
        by_cases ge : 8 ≤ i
        · simp [BitVec.getLsbD_of_ge _ _ ge] at present
        by_cases h : i < 5
        · exact h
        have : i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl <;> simp only [off5,off6,off7,Bool.false_eq_true] at present
      match i with
      | 0 => exact ⟨.int,rfl⟩
      | 1 => exact ⟨.bool,rfl⟩
      | 2 => exact ⟨.str,rfl⟩
      | 3 => exact ⟨.rat,rfl⟩
      | 4 => exact ⟨.float,rfl⟩
      | _+5 => omega
  · intro all
    have absent (t) (miss : ∀ b, tag b ≠ t) : ¬ lo.Has t := by
      intro hit
      obtain ⟨b,eq⟩ := all t hit
      exact miss b eq
    refine ⟨?_,?_,?_,?_⟩
    · simpa [Lower.Has] using absent .range (by intro b; cases b <;> simp [tag])
    · simpa [Lower.Has] using absent (.scalar 5) (by intro b; cases b <;> simp [tag])
    · simpa [Lower.Has] using absent (.scalar 6) (by intro b; cases b <;> simp [tag])
    · simpa [Lower.Has] using absent (.scalar 7) (by intro b; cases b <;> simp [tag])

private theorem observe_join (b : Inference.Base) (xs : List (Value n)) :
    StructuralBase.Scalar b (join xs) ↔ ∃ x ∈ xs, StructuralBase.Scalar b x := by
  induction xs with
  | nil => simp [join, StructuralBase.Scalar]
  | cons x xs ih =>
    cases xs with
    | nil => simp [join]
    | cons y ys => rw [join,StructuralBase.Scalar,ih]; simp

/-- Membership as a representation tag. Parameter contributions are
evaluated at their original names. The fixed part is exactly downward. -/
theorem scalar_output (vars : List Nat) (lo : Lower) (b : Inference.Base) :
    StructuralBase.Scalar b (output ρ vars lo) ↔
      (∃ i ∈ vars, StructuralBase.Scalar b (ρ i).1) ∨ lo.Has (tag b) := by
  rw [output,observe_join]
  constructor
  · rintro ⟨x,mem,observed⟩
    rcases List.mem_append.mp mem with param | bit
    · obtain ⟨i,present,rfl⟩ := List.mem_map.mp param
      exact .inl ⟨i,present,observed⟩
    · obtain ⟨actual,present,rfl⟩ := List.mem_map.mp bit
      have same : actual = b := observed
      subst actual
      exact .inr ((bits_mem lo b).mp present)
  · rintro (⟨i,present,observed⟩ | bit)
    · exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem present),observed⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem ((bits_mem lo b).mpr bit)),rfl⟩

/-- Bare tags stay distinct. Numeric inclusion is obtained from the
union of representations, without an implicit scalar conversion. -/
theorem base_le_output (lo : Lower) (b : Inference.Base) :
    Subtype Included (.base b) (output ρ [] lo) ↔ lo.Has (tag b) := by
  constructor
  · intro sub
    have member := StructuralBase.scalar_preserved sub b rfl
    simpa only [scalar_output,List.not_mem_nil,false_and,exists_false,false_or] using member
  · intro member
    exact ((output_le ρ [] lo _).mp (.refl _)).2 b member

theorem output_inclusion (lo hi : Lower) :
    Subtype Included (output ρ [] lo) (output ρ [] hi) ↔
      ∀ b, lo.Has (tag b) → hi.Has (tag b) := by
  simp [output_le,base_le_output]

/-- No scalar bit or flag of a supported left operand escapes the test. -/
theorem mask_inclusion {lo : Lower} (ok : supported lo) (hi : Lower) :
    Subtype Included (output ρ [] lo) (output ρ [] hi) ↔
      ∀ t, lo.Has t → hi.Has t := by
  rw [output_inclusion]
  constructor
  · intro included t present
    obtain ⟨b,rfl⟩ := (supported_iff lo).mp ok t present
    exact included b present
  · exact fun included b => included (tag b)

/-- Two distinct normal masks cannot become equivalent through decoding. -/
theorem mask_equivalent {lo hi : Lower} (left : supported lo) (right : supported hi)
    (a : lo.Normal) (b : hi.Normal) :
    (Subtype Included (output ρ [] lo) (output ρ [] hi) ∧
      Subtype Included (output ρ [] hi) (output ρ [] lo)) ↔ lo = hi := by
  constructor
  · rintro ⟨up,down⟩
    exact Lower.equal a b fun t =>
      ⟨(mask_inclusion ρ left hi).mp up t,(mask_inclusion ρ right lo).mp down t⟩
  · rintro rfl
    exact ⟨.refl _,.refl _⟩

/-- Merging masks and retaining both sets of parameter names computes a
least upper bound, even if the masks were not in canonical form. -/
theorem output_join (xs ys : List Nat) (lo hi : Lower) (u : Value n) :
    Subtype Included (output ρ (xs ++ ys) (lo.join hi)) u ↔
      Subtype Included (output ρ xs lo) u ∧ Subtype Included (output ρ ys hi) u := by
  simp only [output_le, List.forall_mem_append, Lower.has_join]
  exact ⟨fun ⟨⟨x,y⟩,both⟩ => ⟨⟨x,fun b h => both b (.inl h)⟩,⟨y,fun b h => both b (.inr h)⟩⟩,
    fun ⟨⟨x,l⟩,⟨y,r⟩⟩ => ⟨⟨x,y⟩,fun b h => h.elim (l b) (r b)⟩⟩

/-- A negative port records two independent demands. This is an
intersection at that occurrence. It makes no claim that the caller
has solved every global upper-bound constraint. -/
def input (i : Nat) : Option Lower → Value n
  | none => (ρ i).1
  | some bound => .inter (ρ i).1 (output ρ [] bound)

theorem input_ge (i : Nat) (bound : Lower) (v : Value n) :
    Subtype Included v (input ρ i (some bound)) ↔
      Subtype Included v (ρ i).1 ∧ Subtype Included v (output ρ [] bound) :=
  StructuralBase.inter_is_meet ..

def pair : List (Value n) → Value n
  | [] => .emptyRecord
  | [v] => v
  | v :: w :: ws => .pair v (pair (w :: ws))

def closed (l : Layout) (count : Nat) : Bool :=
  !l.isOpen && !l.auto && l.optional.isEmpty && l.spread.isNone &&
    l.sources.isEmpty && !l.fields.isEmpty && l.fields.length == count

/-- Interpret only the payload of a product, as in FieldInference.Fits.
All field labels and their order belong to the resolved layout. -/
inductive Layer : Tag → List (Value n) → Value n → Prop where
  | parameter {i bound} : bound.all supported →
      Layer (.input i bound) [] (input ρ i bound)
  | scalar {vars lo} : supported lo →
      Layer (.output vars lo) [] (output ρ vars lo)
  | arrow {a x y} : Layer (.arrow a ⟨[],[]⟩) [x,y]
      (.arrow x (Argument ρ a) y (Result ρ a.result))
  | product {l xs} : closed l xs.length →
      Layer (.product l) xs (pair xs)
  | union {xs} : Layer .union xs (join xs)

mutual
  inductive HasType : Ty → Value n → Prop where
    | form {t xs ys v} : Components xs ys → Layer ρ t ys v → HasType (.node t xs) v
  inductive Components : List Ty → List (Value n) → Prop where
    | nil : Components [] []
    | cons {x xs v vs} : HasType x v → Components xs vs → Components (x :: xs) (v :: vs)
end

private def assemble : Tag → List (Value n) → Option (Value n)
  | .input i bound, [] => if bound.all supported then some (input ρ i bound) else none
  | .output vars lo, [] => if supported lo then some (output ρ vars lo) else none
  | .arrow a ⟨[],[]⟩, [x,y] =>
      some (.arrow x (eval ρ (domain a)) y (eval ρ (range a.result)))
  | .product l, xs => if closed l xs.length then some (pair xs) else none
  | .union, xs => some (join xs)
  | _, _ => none

private theorem layer_iff {t : Tag} {xs : List (Value n)} {v : Value n} :
    assemble ρ t xs = some v ↔ Layer ρ t xs v := by
  constructor
  · intro h
    unfold assemble at h
    split at h
    · split at h
      · cases h; exact .parameter ‹_›
      · contradiction
    · split at h
      · cases h; exact .scalar ‹_›
      · contradiction
    · rw [domain_eq, range_eq] at h
      cases h; exact .arrow
    · split at h
      · cases h; exact .product ‹_›
      · contradiction
    · cases h; exact .union
    · contradiction
  · intro h
    cases h with
    | parameter ok | scalar ok | product ok => simp [assemble, ok]
    | arrow => simp [assemble, domain_eq, range_eq]
    | union => rfl

mutual
  def decode : Ty → Option (Value n)
    | .node t xs => (decodeAll xs).bind (assemble ρ t)
  private def decodeAll : List Ty → Option (List (Value n))
    | [] => some []
    | x :: xs => do return (← decode x) :: (← decodeAll xs)
end

theorem decode_iff (x : Ty) (v : Value n) :
    decode ρ x = some v ↔ HasType ρ x v := by
  revert v
  refine Ty.rec (motive_2 := fun xs =>
    ∀ vs, decodeAll ρ xs = some vs ↔ Components ρ xs vs) ?_ ?_ ?_ x
  · intro tag xs ih v
    rw [decode, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨vs, ok, done⟩
      exact .form ((ih vs).mp ok) ((layer_iff ρ).mp done)
    · intro h
      cases h with
      | form parts head => exact ⟨_, (ih _).mpr parts, (layer_iff ρ).mpr head⟩
  · intro vs
    constructor
    · intro h
      rw [decodeAll] at h
      cases h; exact .nil
    · intro h; cases h; rfl
  · intro x xs first rest vs
    simp only [decodeAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, first, rest]
    constructor
    · rintro ⟨v, h, vs, tail, rfl⟩
      exact .cons h tail
    · intro h
      cases h with
      | cons h t => exact ⟨_, h, _, t, rfl⟩

/-- The specification reads the original graphs and never looks at
representatives or at a cache. Both the value and the rows of a nested
arrow use the same instantiation. -/
structure Boundary where
  values : Trace
  rows : Trace
  seeds : Array Lower
  entries : List (Nat × Nat)
  shape : Base

namespace Boundary

variable (b : Boundary)

def originalView : View := ⟨b.shape, Effects.original b.rows.before b.shape.effects⟩

def At (k : Key) (v : Value n) : Prop :=
  ∃ ty, Judgment b.originalView b.values b.entries b.seeds k ty ∧ HasType ρ ty v

def cache (order : List Key) :=
  evaluate ⟨b.shape, Effects.fast b.rows b.shape.effects⟩
    (fast b.values b.entries b.seeds) order

def project (order : List Key) (k : Key) :=
  (lookup (b.cache order) k).bind (decode ρ)

structure Valid (order : List Key) : Prop where
  values : Local.check b.values
  rows : Local.check b.rows
  valuesLive : Region.Registered b.values b.entries
  rowsLive : Region.Registered b.rows b.shape.effects.entries
  count : b.seeds.size = b.values.before.size
  seeded : Region.Seeded b.values b.seeds
  plan : Postorder b.originalView order

variable {b} {order : List Key} {k : Key} {v : Value n}

theorem project_iff (ok : b.Valid order) (requested : k ∈ order) :
    b.project ρ order k = some v ↔ b.At ρ k v := by
  simp only [project, cache, Option.bind_eq_some_iff, At, originalView, decode_iff,
    joint_iff ok.values ok.valuesLive ok.count ok.seeded ok.rows ok.rowsLive ok.plan requested]

/-- A successfully replayed Rust observation serves in place of global
registration hypotheses. Only its reported keys are covered. -/
def measured (s : Replay.Sample) (values rows : Trace) (seeds : Array Lower) (shape : Base) :
    Boundary := ⟨values, rows, seeds, s.entries, shape⟩

theorem measured_iff {values rows : Trace} {seeds : Array Lower} {shape : Base}
    {samples : List Replay.Sample} {s : Replay.Sample} {ty : Ty}
    (ok : Replay.check values seeds rows shape samples) (sample : s ∈ samples)
    (observed : (k,ty) ∈ s.results) :
    let d := measured s values rows seeds shape
    (decode ρ ty = some v ↔ d.At ρ k v) ∧
    d.project ρ s.keys k = decode ρ ty := by
  have eq := (Replay.checked ok).2.2.2 s sample
  refine ⟨?_, congrArg (fun t => Option.bind t (decode ρ)) (eq.projected _ observed)⟩
  simp only [decode_iff, At, measured, originalView]
  constructor
  · exact fun h => ⟨ty, (eq.reference _ observed ty).mpr rfl, h⟩
  · rintro ⟨other, read, valid⟩
    cases (eq.reference _ observed other).mp read
    exact valid

end Boundary

end Yulang.UnifiedInference.SccProjection.Structural.Core
