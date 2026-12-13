import Fresh.UnionProgramProof

/-! A compact operand stack for the monomorphic machine. Overflow affects
    only the current operation. A fused pair contains two pure reads, never
    two computations that might call, abort or suspend. -/
namespace Fresh.WordMachine
open Interval.UnionFlow

inductive Word where
  | small (i : Int64)
  | bit (b : Bool)
  | boxed (v : Value)
  deriving Repr

def unpack : Word → Value
  | .small i => .num i.toInt
  | .bit b => .bit b
  | .boxed v => v

def fits (n : Int) := decide (-2^63 ≤ n ∧ n < 2^63)

def pack : Value → Word
  | .num i => if fits i then .small (Int64.ofInt i) else .boxed (.num i)
  | .bit b => .bit b
  | v => .boxed v

theorem roundtrip (v) : unpack (pack v) = v := by
  cases v with
  | num i =>
    simp only [pack,fits,decide_eq_true_eq]
    split
    next h => exact congrArg Value.num (Int64.toInt_ofInt_of_le h.1 h.2)
    rfl
  | _ => rfl

/-- The flag is the signed overflow test of checked arithmetic. An
    out-of-range result goes through the ordinary arbitrary precision op. -/
def checked (n : Int) (low : Int64) : Option Word :=
  if fits n then some (.small low) else none

def fast : Op → Word → Word → Option Word
  | .add,.small i,.small j => checked (i.toInt + j.toInt) (i+j)
  | .sub,.small i,.small j => checked (i.toInt - j.toInt) (i-j)
  | .mul,.small i,.small j => checked (i.toInt * j.toInt) (i*j)
  | .eq,.small i,.small j => some (.bit (decide (i = j)))
  | .less,.small i,.small j => some (.bit (decide (i < j)))
  | .greater,.small i,.small j => some (.bit (decide (j < i)))
  | _,_,_ => none

theorem checked_exact {n low v} (bits : low.toInt = n.bmod (2^64))
    (ok : checked n low = some v) : unpack v = .num n := by
  simp only [checked,fits,decide_eq_true_eq] at ok
  split at ok
  next h =>
    cases ok
    have back := Int64.toInt_ofInt_of_le h.1 h.2
    rw [Int64.toInt_ofInt] at back
    exact congrArg Value.num (bits.trans back)
  contradiction

theorem fast_exact {op x y v} (ok : fast op x y = some v) :
    binary op (unpack x) (unpack y) = .ok (unpack v) := by
  cases x <;> cases y <;> cases op <;> simp only [fast] at ok <;> try contradiction
  · rw [checked_exact (Int64.toInt_add ..) ok]; rfl
  · rw [checked_exact (Int64.toInt_sub ..) ok]; rfl
  · rw [checked_exact (Int64.toInt_mul ..) ok]; rfl
  all_goals cases ok; simp only [unpack,binary,Int64.toInt_inj,Int64.lt_iff_toInt_lt]

def apply (op : Op) (x y : Word) (k : Word → Outcome) : Outcome :=
  match fast op x y with
  | some v => k v
  | none => (binary op (unpack x) (unpack y)).bind fun v => k (pack v)

theorem applied (op x y) (k : Word → Outcome) (f : Value → Outcome)
    (ih : ∀ v, k v = f (unpack v)) :
    apply op x y k = (binary op (unpack x) (unpack y)).bind f := by
  unfold apply
  split
  next v hit => rw [fast_exact hit]; exact ih v
  simp only [ih,roundtrip]

inductive Source where
  | literal (v : Word)
  | slot (i : Nat)

def read (s : Store) : Source → Word
  | .literal v => v
  | .slot i => pack (s i)

inductive Tape where
  | ret
  | get (src : Source) (k : Tape)
  | pair (x y : Source) (op : Op) (k : Tape)
  | action (p : Option Payload) (k : Tape)
  | save (i : Nat) (body k : Tape)
  | call (i : Nat) (k : Tape)
  | op (op : Op) (k : Tape)
  | test (yes no k : Tape)
  | index (r : ListSpan) (k : Tape)
  | cast (c : Cast) (k : Tape)
  | display (k : Tape)
  | stop

def prepend (x : Source) : Tape → Tape
  | .get y (.op op k) => .pair x y op k
  | k => .get x k

def prepare : Code → Tape
  | .ret => .ret
  | .push v k => prepend (.literal (pack v)) (prepare k)
  | .load i k => prepend (.slot i) (prepare k)
  | .action p k => .action p (prepare k)
  | .save i b k => .save i (prepare b) (prepare k)
  | .call i k => .call i (prepare k)
  | .op op k => .op op (prepare k)
  | .test a b k => .test (prepare a) (prepare b) (prepare k)
  | .index r k => .index r (prepare k)
  | .cast c k => .cast c (prepare k)
  | .display k => .display (prepare k)
  | .stop => .stop

def run (f : Runner) (s : Store) : Tape → List Word → Outcome
  | .ret,[v] => .ok (unpack v)
  | .get x k,vs => run f s k (read s x::vs)
  | .pair x y op k,vs => apply op (read s x) (read s y) fun w => run f s k (w::vs)
  | .action p k,vs =>
    ((p.map Payload.execute).getD .stuck).bind fun v => run f s k (pack v::vs)
  | .save i b k,v::vs =>
    (run f (put s i (unpack v)) b []).bind fun w => run f s k (pack w::vs)
  | .call i k,v::vs => (f i (unpack v)).bind fun w => run f s k (pack w::vs)
  | .op op k,w::v::vs => apply op v w fun u => run f s k (u::vs)
  | .test a b k,v::vs =>
    (choose (unpack v) (fun _ => run f s a []) (fun _ => run f s b [])).bind
      fun w => run f s k (pack w::vs)
  | .index r k,v::vs => (r.read s (unpack v)).bind fun w => run f s k (pack w::vs)
  | .cast c k,v::vs => run f s k (pack (c.run (unpack v))::vs)
  | .display k,v::vs => run f s k (pack (.text (showValue (unpack v)))::vs)
  | .stop,v::_ => stop (unpack v)
  | _,_ => .stuck

theorem fused (x k f s vs) : run f s (prepend x k) vs = run f s k (read s x::vs) := by
  unfold prepend
  split <;> rfl

theorem prepared (e f s vs) : run f s (prepare e) vs = exec f s e (vs.map unpack) := by
  induction e generalizing s vs with
  | ret =>
    cases vs with
    | nil => rfl
    | cons _ vs => cases vs <;> rfl
  | push v k ih | load i k ih =>
    simp only [prepare,fused,read,ih,List.map_cons,roundtrip,exec]
  | action p k ih => simp only [prepare,run,ih,List.map_cons,roundtrip,exec]
  | op op k ih =>
    cases vs with
    | nil => rfl
    | cons y vs =>
      cases vs with
      | nil => rfl
      | cons x vs =>
        simp only [prepare,run,List.map_cons,exec]
        exact applied op x y _ _ (fun u => ih s (u::vs))
  | _ => cases vs <;> simp only [prepare,run, *,List.map_cons,List.map_nil,roundtrip,exec]

def words : Tape → Nat
  | .ret | .stop => 1
  | .action p k => 1 + Action.words p + words k
  | .get _ k | .pair _ _ _ k | .call _ k | .op _ k | .index _ k
  | .cast _ k | .display k => 1 + words k
  | .save _ b k => 1 + words b + words k
  | .test a b k => 1 + words a + words b + words k

theorem prepend_size (x k) : words (prepend x k) ≤ 1 + words k := by
  unfold prepend
  split <;> simp only [words] <;> omega

theorem bounded (e) : words (prepare e) ≤ Specialize.words e := by
  induction e with
  | push v k ih | load i k ih =>
    rw [prepare,Specialize.words]
    exact Nat.le_trans (prepend_size ..) (Nat.add_le_add_left ih _)
  | _ => simp only [prepare,words,Specialize.words]; omega

end Fresh.WordMachine
