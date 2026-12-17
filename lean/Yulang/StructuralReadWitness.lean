import Yulang.StructuralReadExecution

/-!
An instance of the connection from a measured Rust read to a §6 call.
The snapshot comes from `check_visibility_traces` with this additional input.

```
our f h x = if true: h x else: g h x
our g h x = if true: h x else: f h x
say (f (\x -> x) 5)
```

This is the sample for the second function. The callback imports row 9,
represented by 5, and its result uses that very same **original** row.
The negative test tries to use the representative instead. The example
checks the type read by Rust and its use by a resolved core client.
It does not translate or run the recursive source above.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Witness

open Call (Op Pick)
open QualifiedExecution.ProductPackets
open InfiniteRowHygiene (emptyRow)
open RecursiveExecution (pureType)
open Region (Lower)

private def values : Trace :=
  ⟨#[[], [6], [14], [], [], [], [1], [19], [], [], [], [1,16], [17], [7], [12,13],
     [], [6,11], [12], [2], [17,18]], [1,6,10,12,15,17],
    #[0,1,12,3,4,5,1,12,8,9,10,1,12,12,12,15,1,12,12,12], Array.replicate 20 []⟩

private def rows : Trace :=
  ⟨#[[6], [], [10], [], [5], [9], [4,7], [3,2], [9], [5], [8,11], [1,0]],
    [5,9], #[5,1,5,3,5,5,5,5,5,5,5,5], Array.replicate 12 []⟩

private def bool : Lower := ⟨2,false,false⟩
private def seeds : Array Lower :=
  ((Array.replicate 20 Lower.empty).setIfInBounds 10 bool).setIfInBounds 15 bool

private def shape : Base :=
  ⟨⟨20, [(0,11,12,5),(3,1,2,0),(4,0,3,1),(5,16,17,9),(8,6,7,2),(9,5,8,3)],
    [],[],[],[],[],[],[],[]⟩, [], [(10,bool),(15,bool)], [],[],[],[],[],[],[],[],[],
    ⟨[],[],[],[],[],[],[(5,[9]),(9,[5])],[],[],[],[9]⟩, ⟨[],[],[],[]⟩⟩

private def arg (i : Nat) := Ty.node (.input i none) []
private def result (i : Nat) := Ty.node (.output [i] Lower.empty) []
private def arrow (r : Effects.Result) (x y : Ty) :=
  Ty.node (.arrow ⟨[],false,r⟩ ⟨[],[]⟩) [x,y]
private def parameter := arrow (.imported 9 (some [],[],[]) []) (result 6) (arg 17)
private def returned (i : Nat) := arrow (.emitted [(i,false,[])] []) (arg 6) (result 17)
private def fn (i : Nat) := arrow (.emitted [] []) parameter (returned i)

private def sample (i : Nat) : Replay.Sample :=
  let entries := [(6,1,6),(17,12,17)]
  ⟨[(⟨16,entries,[1],[],[6],true⟩,Lower.empty), (⟨7,entries,[12],[],[17],true⟩,Lower.empty)],
    [⟨2,[(9,5,9)],[5],[],[9],true⟩,⟨3,[(9,5,9)],[3],[],[],true⟩],
    [((16,true),result 6), ((17,false),arg 17), ((5,false),parameter), ((6,false),arg 6),
     ((7,true),result 17), ((8,true),returned i), ((9,true),fn i)]⟩

private theorem recorded : Replay.check values seeds rows shape [sample 9] = true := by
  decide +kernel

example : Replay.check values seeds rows shape [sample 5] = false := by decide +kernel

/- Compare the original four-tag boundary with the extended one. -/
private def legacySupported (lo : Lower) : Bool := !lo.range && lo.scalars.toNat < 8

example : legacySupported ⟨16,false,false⟩ = false := by rfl
example (lo : Lower) (old : legacySupported lo) : supported lo := by
  simp only [legacySupported, supported, Bool.and_eq_true, decide_eq_true_eq] at old ⊢
  exact ⟨old.1, Nat.lt_trans old.2 (by decide)⟩

example (ρ : Parameters n) : decode ρ (.node (.output [] ⟨8,false,false⟩) []) =
    some (.union (.base .int) (.base .rat)) := by rfl
example (ρ : Parameters n) : decode ρ (.node (.output [] ⟨16,false,false⟩) []) =
    some (.union (.base .int) (.union (.base .rat) (.base .float))) := by rfl
example (ρ : Parameters n) : decode ρ (.node (.output [] ⟨32,false,false⟩) []) = none := by rfl
example (ρ : Parameters n) : decode ρ (.node (.output [] ⟨0,false,true⟩) []) = none := by rfl

example (ρ : Parameters n) : decode ρ (.node (.input 2 (some ⟨8,false,false⟩)) []) =
    some (.inter (ρ 2).1 (.union (.base .int) (.base .rat))) := by rfl

open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)

example : ¬ Subtype Included (.base .rat : Value n) (.base .float) :=
  StructuralBase.distinct_bases_not_subtypes (by decide)

example (ρ : Parameters n) :
    Subtype Included (output ρ [] ⟨8,false,false⟩) (output ρ [] ⟨16,false,false⟩) := by
  apply (output_inclusion ρ _ _).mpr
  intro b
  cases b <;> simp [Lower.Has,tag] <;> decide

example (ρ : Parameters n) :
    ¬ Subtype Included (output ρ [] ⟨16,false,false⟩) (output ρ [] ⟨8,false,false⟩) := by
  intro h
  have denied : ¬ Lower.Has ⟨8,false,false⟩ (tag .float) := by simp [Lower.Has,tag]; decide
  exact denied ((output_inclusion ρ _ _).mp h .float rfl)

/- There are no resolvable heads, members or implementation bodies.
The total role declaration still has to declare its associated slot. -/
private def library : Roles.AssocEnv := ⟨[], by simp⟩

private def methods (n : Nat) (Leaf : Type) : MethodInference.Decls n Op (Data Leaf) where
  visible := library
  roles _ := ⟨0, fun _ => some none, by simp⟩
  decreasing := by simp [Roles.WellFormed, library, Roles.AssocEnv.cores]
  fields _ := none
  layouts _ := none
  result _ := 0
  methods _ := none
  references _ := none

def empty (n : Nat) (Leaf : Type) : DictionaryParameters.Decls n Op (Data Leaf) where
  core := ⟨methods n Leaf, [], [], fun _ => none⟩
  library := library
  decreasing := by simp [Roles.WellFormed, library, Roles.AssocEnv.cores]
  layout _ := .atom
  meaning _ := .bottom
  effects _ _ _ := emptyRow
  body _ := none

variable {n : Nat} {Leaf : Type} (sig : Signature Op Bool) (tag : Leaf → Inference.Base)

theorem ready : Call.Ready sig tag (empty n Leaf) := by
  constructor
  · constructor
    · constructor
      · intro _ h; cases h
      · intro _; exact ⟨none,rfl⟩
    · intro _ h; cases h
  · simp [RecursiveJudgment.UniqueNames, empty]
  · rfl
  · intro _ h; cases h

def callback (ρ : Parameters n) : Value n :=
  .arrow (ρ 6).1 emptyRow (ρ 17).1 (ρ 9).2

def observed := Boundary.measured (sample 9) values rows seeds shape

private theorem decode_fn (ρ : Parameters n) :
    decode ρ (fn 9) = some (.arrow (callback ρ) emptyRow (callback ρ) emptyRow) := by
  have e : (fun _ : Directed.Occurrence n Op => False ∨ False) = emptyRow := by
    funext o; exact or_false False
  have r : eval ρ (range (.emitted [(9,false,[])] [])) = (ρ 9).2 := by
    funext o; apply propext; rw [call_iff]; simp
  change some (StructuralBase.Ty.arrow (callback ρ) emptyRow
    (.arrow (ρ 6).1 emptyRow (ρ 17).1 (eval ρ (range (.emitted [(9,false,[])] []))))
      (fun _ => False ∨ False)) = _
  rw [e,r]; rfl

/-- The same original name appears at two different polarities. For
every valuation, including arbitrary signed row 9, it gives one and
the same core callback type in both positions. -/
theorem shared (ρ : Parameters n) :
    observed.At ρ (9,true) (.arrow (callback ρ) emptyRow (callback ρ) emptyRow) :=
  (Boundary.measured_iff ρ (k := (9,true)) (ty := fn 9) recorded (.head _)
    (by simp [sample])).1.mp (decode_fn ρ)

def types (ρ : Parameters n) : Call.Types n :=
  ⟨pureType (ρ 6).1, ((ρ 17).1,(ρ 9).2), emptyRow, pureType (ρ 6).1⟩

/-- Applying the returned function at the actual parameter type gives
the caller's choice for row 9 as an effect bound, independently of row 5. -/
theorem apply_returned (ρ : Parameters n) (a b : Call.Layout)
    (f : Call.Eval n Leaf (.arrow a b)) (x : Call.Eval n Leaf a)
    (inputs : (types ρ).GoodInputs sig tag a b f x) (cut : Nat) :
    Call.collect (.returned (9,true)) (.value (6,false)) (observed.project ρ (sample 9).keys) =
      some (types ρ) ∧
    (types ρ).result = ((ρ 17).1, (ρ 9).2) ∧
    (types ρ).Runs sig tag (empty n Leaf) a b f x cut := by
  have proof := Call.measured (types ρ) sig tag (empty n Leaf) a b f x
    (ρ := ρ) (fn := .returned (9,true)) (arg := .value (6,false))
    (ft := fn 9) (xt := arg 6) recorded (.head _)
    (by simp [Pick.key, sample]) (by simp [Pick.key, sample]) (by rw [decode_fn]; rfl)
    rfl (.refl _) (ready sig tag) inputs cut
  refine ⟨proof.1, ?_, proof.2.2.2⟩
  simp [Call.Types.result, types, pureType, InfiniteOperationalCorrespondence.empty_join]

/-- A concrete inhabitant for every supplied leaf and every choice of
the latent row. Identity never uses its permitted effects. -/
theorem identity (v : Leaf) (row : Row n) (cut : Nat) :
    let ρ : Parameters n := fun i => (.base (tag v), if i = 9 then row else emptyRow)
    (types ρ).Runs sig tag (empty n Leaf) .atom .atom
      (PartialEvaluation.done (fun x => x)) (PartialEvaluation.done (.leaf v)) cut := by
  intro ρ
  refine (apply_returned sig tag ρ .atom .atom _ _ ?_ cut).2.2
  constructor
  · intro arg h
    exact PartialEvaluation.Meets.mono h (fun _ m => False.elim m) (fun _ => id)
  · exact OperationPackets.Fits.scalar

end Yulang.UnifiedInference.SccProjection.Structural.Core.Witness
