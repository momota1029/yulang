import Fresh.EffectTwiceSteps

/-! One resolved operation at a fixed handler position. Allocate a
    separate caller type for each occurrence, before solving the common
    state interval. The rank-two binders themselves have no source IDs. -/
namespace Fresh.Effect
open Interval
open Scc.Constrained (vars after lt_after)

def Source.typeNames {Γ a} : Source Γ a → List Nat
  | .var _ | .lit _ => []
  | .send k x => k.args.flatMap vars ++ x.typeNames
  | .endo t f => vars t ++ f.typeNames
  | .bind x y | .pair x y | .app x y | .handle _ _ x y => x.typeNames ++ y.typeNames
  | .branch _ x l r => x.typeNames ++ l.typeNames ++ r.typeNames
  | .fst x | .snd x | .fn _ x | .consumer _ x => x.typeNames

namespace Twice

inductive Batch : List Shape → Shape → Type where
  | done (body : Source Γ a) : Batch Γ a
  | invoke (make : Source Γ EndoShape) (tail : Batch (EndoShape :: Γ) a) : Batch Γ a

namespace Batch
open Payload (Inputs)
variable {Γ : List Shape} {a : Shape}

def names {Γ a} : Batch Γ a → List Nat
  | .done body => body.typeNames
  | .invoke f tail => f.typeNames ++ tail.names

def slots {Γ a} : Batch Γ a → Nat → List Nat
  | .done _, _ => []
  | .invoke _ tail, start => start :: tail.slots (start+1)

def source (m : Nat) {Γ a} : Batch Γ a → Nat → Source Γ a
  | .done body, _ => body
  | .invoke f tail, start => .bind (response f (.var start) m) (tail.source m (start+1))

def resolve {Γ a} : Batch Γ a → Option (Steps Γ a)
  | .done body => body.lower.map .done
  | .invoke f tail => f.lower.bind fun p => tail.resolve.map (.invoke p)

theorem erase (b : Batch Γ a) (m start) :
    (b.source m start).lower = b.resolve.map (Steps.lower m) := by
  induction b generalizing start with
  | done body =>
    rw [source,resolve]
    cases body.lower <;> rfl
  | invoke f tail ih =>
    rw [source,resolve,Source.lower,Twice.lower,ih]
    cases f.lower <;> cases tail.resolve <;> rfl

theorem slots_ge (b : Batch Γ a) (start j) (mem : j ∈ b.slots start) : start ≤ j := by
  induction b generalizing start with
  | done => contradiction
  | invoke _ _ ih =>
    rcases List.mem_cons.mp mem with h | h
    · exact Nat.le_of_eq h.symm
    · exact Nat.le_trans (Nat.le_succ _) (ih _ h)

theorem distinct (b : Batch Γ a) (start) : (b.slots start).Nodup := by
  induction b generalizing start with
  | done => exact .nil
  | invoke _ tail ih =>
    exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl start (tail.slots_ge _ _ h),ih _⟩

def old (b : Batch Γ a) (i : Inputs) :=
  b.names ++ (StateProblem.mk ⟨[],[]⟩ i.base i.reserved).names

def start (b : Batch Γ a) (i : Inputs) := after (b.old i)

def locals (b : Batch Γ a) (i : Inputs) := b.slots (b.start i)

def config (b : Batch Γ a) (i : Inputs) :=
  { i with reserved := b.locals i ++ b.names ++ i.reserved }

theorem fresh (b : Batch Γ a) (i) {x j} (used : x ∈ b.old i) (new : j ∈ b.locals i) :
    x < j := Nat.lt_of_lt_of_le (lt_after used) (b.slots_ge _ _ new)

theorem two_slots (f : Source Γ EndoShape) (g : Source (EndoShape :: Γ) EndoShape)
    (tail : Batch (EndoShape :: EndoShape :: Γ) a) (j) :
    (invoke f (invoke g tail)).slots j = j :: (j+1) :: tail.slots (j+2) := rfl

end Batch
end Twice
end Fresh.Effect
