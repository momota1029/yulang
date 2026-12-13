import Fresh.Fatal

/-! Resolved interpolation for non-returning calls. The source joins
    the expanded parts. The target appends to a single accumulator
    only when the corresponding abort arm is taken. -/
namespace Fresh.Effect.Branch.CaseTable

inductive MessagePart where
  | text (s : String)
  | payload
  | arg (i : Nat)

structure Message where
  parts : List MessagePart

instance : Coe String Message := ⟨fun s => ⟨[.text s]⟩⟩

namespace Message

structure Frame where
  payload : Option String
  arg : Nat → Option String

def part (f : Frame) : MessagePart → Option String
  | .text s => some s
  | .payload => f.payload
  | .arg i => f.arg i

def expand (f : Frame) : List MessagePart → Option String
  | [] => some ""
  | p :: ps => (part f p).bind fun s => (expand f ps).map (s ++ ·)

def write (f : Frame) : List MessagePart → String → Option String
  | [], acc => some acc
  | p :: ps, acc => (part f p).bind fun s => write f ps (acc ++ s)

theorem write_eq (f ps acc) :
    write f ps acc = (expand f ps).map (acc ++ ·) := by
  induction ps generalizing acc with
  | nil => simp [write,expand]
  | cons p ps ih =>
    cases h : part f p <;> simp [write,expand,h,ih,Option.map_map,Function.comp_def,
      String.append_assoc]

def render (m : Message) (f : Frame) := write f m.parts ""

theorem render_eq (m : Message) (f) : m.render f = expand f m.parts := by
  rw [render,write_eq]
  cases expand f m.parts <;> simp

def allows (payload : Bool) (n : Nat) : MessagePart → Bool
  | .text _ => true
  | .payload => payload
  | .arg i => decide (i < n)

def Bound (m : Message) (payload : Bool) (n : Nat) :=
  ∀ p ∈ m.parts, allows payload n p = true

theorem available (f : Frame) (n) (args : ∀ i, (f.arg i).isSome = decide (i < n))
    (m : Message) :
    (expand f m.parts).isSome = true ↔ m.Bound f.payload.isSome n := by
  have one (p) : (part f p).isSome = allows f.payload.isSome n p := by
    cases p <;> simp [part,allows,args]
  unfold Bound
  induction m.parts with
  | nil => simp [expand]
  | cons p ps ih =>
    rw [expand,Option.isSome_bind]
    cases h : part f p <;> have e := one p <;> rw [h] at e <;>
      simp [← e,ih]

/-- The two resolved fields of the diagnostic in lib/std/list.yu.
    A list index is signed even when the list elements are not. -/
def bounds : Message :=
  ⟨[.text "index ",.arg 0,.text " out of bounds for length ",.arg 1]⟩

def fields (i : Int) (n : Nat) : Frame :=
  ⟨none,fun | 0 => some (toString i) | 1 => some (toString n) | _ => none⟩

def diagnostic (i : Int) (n : Nat) :=
  "index " ++ toString i ++ " out of bounds for length " ++ toString n

theorem bounds_eq (i n) : bounds.render (fields i n) = some (diagnostic i n) := by
  simp [bounds,render,write,part,fields,diagnostic]

open Yulang.NominalListViews
variable {k : Nat} {α : Type}

def index (xs : List α) (i : Int) : Option (Fatal.Run k α) :=
  match integerIndex xs i with
  | some x => some (Fatal.value x)
  | none => (bounds.render (fields i xs.length)).map Fatal.stop

theorem index_eq (xs : List α) (i : Int) :
    index (k := k) xs i = some (Fatal.index (diagnostic i xs.length) xs i) := by
  unfold index Fatal.index
  cases integerIndex xs i <;> simp [bounds_eq,Fatal.require]

theorem index_stop (xs : List α) (i : Int) (s : String) :
    index (k := k) xs i = some (Fatal.stop s) ↔
      ¬ ValidIndex xs i ∧ s = diagnostic i xs.length := by
  rw [index_eq,← integerIndex_none_iff]
  unfold Fatal.index
  cases integerIndex xs i <;> simp [Fatal.require,Fatal.value,Fatal.stop,eq_comm]

end Message
end Fresh.Effect.Branch.CaseTable
