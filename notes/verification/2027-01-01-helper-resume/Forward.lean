import Yulang.Directed

namespace Forward
open Yulang.Directed

variable {P Q R V A B C : Type}

/-- For a fixed prefix, arguments are computed independently of the
    resumption. Pending work includes transport of the reply and result. -/
def Once (run : (R → V) → P → A) (arg : P → R) (after : P → V → A) : Prop :=
  ∀ k x, run k x = after x (k (arg x))

theorem relay (run : (R → V) → P → A) (arg : P → R) (after : P → V → A)
    (linear : Once run arg after) (prepare : Q → P)
    (incoming : R → R) (outgoing : V → V) (next : Q → A → B) :
    Once (fun k x => next x (run (fun r => outgoing (k (incoming r))) (prepare x)))
      (fun x => incoming (arg (prepare x)))
      (fun x v => next x (after (prepare x) (outgoing v))) := by
  intro k x
  simp only [linear _ _]

theorem selected {n : Nat} {K : Type} [DecidableEq K]
    (keys : List K) (o : Occurrence n K) (hit : Capturable keys o)
    (arm : (R → Computation n K P R A) → P → Computation n K P R B)
    (arg : P → R) (after : P → Computation n K P R A → Computation n K P R B)
    (linear : Once arm arg after) (payload : P)
    (resume : R → Computation n K P R A) (normal : A → Computation n K P R B) :
    Computation.shallowHandle keys normal (fun _ x k => arm k x)
      (.request o payload resume) = after payload (resume (arg payload)) := by
  simp [Computation.shallowHandle, hit, linear resume]

/-- Installing the live frames before the resumed suffix leaves both in order. -/
theorem insertFrames (owner younger frames : List C) :
    let tmp := younger ++ frames
    owner ++ (tmp.drop younger.length ++ tmp.take younger.length) =
      (owner ++ frames) ++ younger := by
  simp

/-- Depth is charged while the helper and resumed suffix are both live. -/
theorem depth (used saved extra limit : Nat) :
    (used + extra ≤ limit ∧ saved ≤ limit - (used + extra)) ↔
      used + saved + extra ≤ limit := by
  rw [Nat.add_right_comm used saved extra]
  constructor
  · rintro ⟨h, e⟩
    have h₂ := Nat.add_le_add_left e (used + extra)
    rw [Nat.add_sub_of_le h] at h₂
    exact h₂
  · intro h
    have h₁ := Nat.le_trans (Nat.le_add_right _ _) h
    refine ⟨h₁, Nat.le_of_add_le_add_left (a := used + extra) ?_⟩
    rwa [Nat.add_sub_of_le h₁]

#print axioms relay
#print axioms selected
#print axioms insertFrames
#print axioms depth
end Forward
