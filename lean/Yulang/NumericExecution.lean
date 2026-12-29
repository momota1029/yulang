import Yulang.NumericDispatch
import Yulang.Binary64Replay
import Yulang.Binary64Integer

/-!
# From the linear packed machine to the physical bits of a receiver

Start at `execution`. For any bounded trace there is a terminating
execution. Every execution chooses exactly the semantically required
widening, or none. Whenever a concrete operand belongs to the source,
the chosen dictionary gets the same converted value as in the reference
semantics. The observation type may inspect bits, not just numeric equality.
-/
namespace Yulang.UnifiedInference.NumericDispatch

open Fresh (Base)
open Fresh.Interval.UnionFlow (Value)
open AssociatedBounds (Admissible)
open DispatchRepresentation (bit)
open DispatchChain (Trace Words arity Required ValidTrace denote)
open Binary64Bands.Plan (compute fits_output compute_eq faithful)

def real (n : Int) (d : Nat) (hd : 0 < d) :=
  let neg := decide (n < 0)
  Binary64.ofWord ⟨compute neg n.natAbs d,by rw [compute_eq]; exact fits_output _ _ _ hd⟩

theorem real_eq (x : Rat) :
    real x.num x.den (Nat.pos_of_ne_zero x.den_nz) = Fresh.Number.toFloat x := by
  have eq : (⟨compute (decide (x.num < 0)) x.num.natAbs x.den,by
      rw [compute_eq]; exact fits_output _ _ _ (Nat.pos_of_ne_zero x.den_nz)⟩ : Fin (2^64)) =
        Binary64.toWord (Fresh.Number.toFloat x) :=
    Fin.ext (faithful _ _ _ (Nat.pos_of_ne_zero x.den_nz))
  simp only [real,eq,Binary64.ofWord_toWord]

def whole (n : Int) : Binary64.Value :=
  let neg := decide (n < 0)
  Binary64.ofWord ⟨Binary64Bands.Plan.Integer.computeInt neg n.natAbs,by
    rw [Binary64Bands.Plan.Integer.computeInt_eq,compute_eq]
    exact fits_output _ _ _ (by decide)⟩

theorem whole_eq (n : Int) : whole n = real n 1 (by decide) := by
  unfold whole real
  apply congrArg Binary64.ofWord
  apply Fin.ext
  exact Binary64Bands.Plan.Integer.computeInt_eq _ _

def fast : Base → Value → Value
  | .float,.num n => .float (whole n)
  | .float,.rat q => .float (real q.num q.den (Nat.pos_of_ne_zero q.den_nz))
  | .rat,.num n => .rat (Rat.ofInt n)
  | _,v => v

theorem same (b : Base) (v : Value) : fast b v = convert b v := by
  cases b with
  | float =>
    cases v with
    | num i => exact congrArg Value.float ((whole_eq i).trans (real_eq (Rat.ofInt i)))
    | rat q => exact congrArg Value.float (real_eq q)
    | _ => rfl
  | _ => cases v <;> rfl

/-- §3.1, §4.6. Once the invariant element has a single representation,
only the replacement needs conversion. An invalid index is handled by the
bounds check before the update. -/
theorem replace_iff {b : Base} {xs : List Value} {i : Nat}
    (fixed : ∀ x ∈ xs, Value.kind x = b) (valid : i < xs.length) (v : Value) :
    (∀ x ∈ xs.set i (fast b v), Value.kind x = b) ↔ v.kind.below b := by
  rw [same, ← kind_iff]
  constructor
  · exact fun h => h _ (List.mem_set valid _)
  · intro hv x hx
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact fixed x old
    · exact hv

def selected (words : Words) (sites : List Nat) :=
  PackedDispatch.Rust.decideKey (PackedDispatch.aggregate words sites)

def use {α} (words : Words) (sites : List Nat) (v : Value)
    (dispatch : Base → Value → α) :=
  (selected words sites).map fun b => dispatch b (fast b v)

variable {ι : Type} {cap : ι → Base} {cs : Trace ι} {sites : List Nat}
    {b : Base} {v : Value}

theorem execution (cap : ι → Base) (valid : ValidTrace cs)
    (inside : ∀ j ∈ sites, j < arity cs) :
    (∃ k w, k ≤ DispatchChain.Machine.pops cs ∧ DispatchChain.Machine.Execution cap cs k w) ∧
    ∀ k w, DispatchChain.Machine.Execution cap cs k w →
      k ≤ DispatchChain.Machine.pops cs ∧
      (∀ b, selected w sites = some b ↔ Required cap cs sites b) ∧
      (selected w sites = none ↔ ∀ b, ¬Required cap cs sites b) ∧
      ∀ b, selected w sites = some b → ∀ ξ, Admissible cap ξ →
        ∀ v : Value, (∃ i ∈ sites, denote cap cs i ξ (.scalar (bit v.kind))) →
        (fast b v).kind = b ∧
        ∀ {α : Type} (dispatch : Base → Value → α),
          use w sites v dispatch = some (dispatch (convert b v).kind (convert b v)) := by
  obtain ⟨steps,lim,ex⟩ := DispatchChain.Machine.total cap valid
  refine ⟨⟨steps,_,lim,ex⟩,?_⟩
  intro k w run
  have spec : ∀ b, selected w sites = some b ↔ Required cap cs sites b :=
    DispatchChain.Machine.exact_iff valid run inside
  refine ⟨(DispatchChain.Machine.sound valid run).1,spec,?_,?_⟩
  · simp only [← spec]
    cases selected w sites <;> simp
  intro b found ξ ok v actual
  have kind := target ((spec b).mp found) ok actual
  simp only [use,found,Option.map_some,same,kind]
  exact ⟨True.intro,fun _ => True.intro⟩

end Yulang.UnifiedInference.NumericDispatch
