import Fresh.EffectJointSafety

/-! Encode the two fixed signatures in the existing signed-zone
    machine. Decoding a reply is total; every typed reply has a
    representative. Operation numbers are local to this embedding. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults
variable {A : Type} {n : Nat}

def keyOf : Op → Key
  | .number p => ⟨p,0⟩
  | .flag p => ⟨p,1⟩

theorem same_key (o p : Op) : keyOf o = keyOf p ↔ o = p := by
  cases o <;> cases p <;> simp [keyOf]

theorem parent_permission (m : Permission) (o : Op) :
    m.allows (keyOf o) = m.admits o.parent := by
  cases m <;> cases o <;> rfl

def encodeInt : Int → Nat
  | .ofNat i => i * 2
  | .negSucc i => i * 2 + 1

def decodeInt (x : Nat) : Int :=
  if x % 2 = 0 then Int.ofNat (x / 2) else Int.negSucc (x / 2)

theorem round_int (i) : decodeInt (encodeInt i) = i := by
  cases i with
  | ofNat a =>
    rw [decodeInt,encodeInt,ite_eq_left (by omega)]
    exact congrArg Int.ofNat (by omega)
  | negSucc a =>
    rw [decodeInt,encodeInt,ite_eq_right (by omega)]
    exact congrArg Int.negSucc (by omega)

def encode : (o : Op) → o.Reply → Nat
  | .number _, i => encodeInt i
  | .flag _, b => Bool.toNat b

def decode : (o : Op) → Nat → o.Reply
  | .number _, i => decodeInt i
  | .flag _, i => decide (i ≠ 0)

theorem round_reply (o : Op) (v : o.Reply) : decode o (encode o v) = v := by
  cases o with
  | number => exact round_int _
  | flag => cases v <;> rfl

def trace (z : Zone n) : Tree A → Trace n (Option A)
  | .fail => .ret none
  | .done a => .ret (some a)
  | .request o i k => .ask (Fresh.Effect.origin z (keyOf o)) (encodeInt i) fun a => trace z (k (decode o a))

def marked (z : Zone n) (ops : List Op) (m : Mark n) :=
  ∃ o ∈ ops, m = Fresh.Effect.origin z (keyOf o)

theorem marked_exact (z : Zone n) (ops : List Op) (o) :
    marked z ops (Fresh.Effect.origin z (keyOf o)) ↔ o ∈ ops := by
  constructor
  · rintro ⟨p,mem,eq⟩
    cases (same_key o p).mp (congrArg Mark.key eq)
    exact mem
  · exact fun h => ⟨o,h,rfl⟩

def postValue (p : A → Prop) : Option A → Prop
  | none => False
  | some v => p v

theorem trace_exact (z : Zone n) (ops : List Op) (p : A → Prop) (t : Tree A) :
    (trace z t).Fits (marked z ops) (postValue p) ↔ Tree.Safe ops p t := by
  induction t with
  | fail | done => rfl
  | request o i k ih =>
    simp only [trace,Trace.Fits,Tree.Safe,marked_exact,ih]
    apply and_congr_right
    intro _
    constructor
    · intro all x
      have h := all (encode o x)
      rwa [round_reply] at h
    · exact fun all x => all (decode o x)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
