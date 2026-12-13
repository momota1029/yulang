import Fresh.Primitive
import Fresh.EffectTrace

/-! §3.1. Primitive instances only. The role supplies the body.
    The field plan clips it once and places the padding before, inside,
    or after the prefix, in Unicode scalar units. Reference order follows
    yulang2-oracle:lib/std/core/fmt.yu. -/
namespace Fresh.ScriptFormat
open Effect

inductive Kind where
  | display | debug | lower | upper
  deriving DecidableEq

def Available : Kind → Base → Prop
  | .display,_ | .debug,_ => True
  | .lower,t | .upper,t => t = .int

def domain : Kind → Base.Mask
  | .display | .debug => fun _ => true
  | .lower | .upper => Base.principal .int

theorem instance_exact (k : Kind) (a : Base) : domain k a = true ↔ Available k a := by
  cases k <;> cases a <;> simp [domain, Base.principal, Base.below, Available]

theorem complete (k : Kind) (inputs : Base.Mask) :
    Base.Sub inputs (domain k) ↔ ∀ a, inputs a → Available k a := by
  simp only [Base.Sub, instance_exact]

inductive Align where
  | left | right | center

structure Spec where
  kind : Kind
  align : Align := .right
  fill : Option Char := none
  zero : Bool := false
  alternate : Bool := false
  plus : Bool := false
  width : Nat := 0
  precision : Option Nat := none

abbrev Text := List Char

def clip (s : Spec) (body : Text) :=
  match s.precision with
  | none => body
  | some n => body.take n

def head (s : Spec) (xs : Text) : Text :=
  let sign := if s.plus && xs.head? != some '-' then ['+'] else []
  let tag := match s.kind,s.alternate with
    | .lower,true => ['0','x']
    | .upper,true => ['0','X']
    | _,_ => []
  sign ++ tag

def padding (s : Spec) (n : Nat) := List.replicate n (s.fill.getD (if s.zero then '0' else ' '))

def reference (s : Spec) (body : Text) :=
  let xs := clip s body
  let h := head s xs
  let text := h ++ xs
  let n := s.width - text.length
  match s.align with
  | .left => text ++ padding s n
  | .center => padding s (n/2) ++ text ++ padding s (n-n/2)
  | .right => if s.zero then h ++ padding s n ++ xs else padding s n ++ text

structure Plan where
  before : Nat
  inside : Nat
  after : Nat

def plan (s : Spec) (n : Nat) : Plan :=
  match s.align with
  | .left => ⟨0,0,n⟩
  | .center => ⟨n/2,0,n-n/2⟩
  | .right => if s.zero then ⟨0,n,0⟩ else ⟨n,0,0⟩

def emit (s : Spec) (body : Text) : Text :=
  let xs := clip s body
  let h := head s xs
  let p := plan s (s.width - (h.length + xs.length))
  padding s p.before ++ h ++ padding s p.inside ++ xs ++ padding s p.after

theorem correct (s : Spec) (body : Text) : emit s body = reference s body := by
  cases h : s.align <;> cases z : s.zero <;>
    simp [emit,reference,plan,h,z,padding,List.append_assoc]

theorem allocation (s : Spec) (n : Nat) :
    let p := plan s n
    p.before + p.inside + p.after = n := by
  cases h : s.align <;> cases z : s.zero <;> simp [plan,h,z] <;> omega

theorem size (s : Spec) (body : Text) :
    let xs := clip s body
    (emit s body).length = max s.width ((head s xs).length + xs.length) := by
  have count := allocation s (s.width - ((head s (clip s body)).length + (clip s body).length))
  simp only [emit, padding, List.length_append, List.length_replicate]
  dsimp only at count
  omega

/-- Each field is evaluated once. A suspended field keeps the unprocessed
    suffix, even when a handler chooses several different answers. -/
def interpolate (render : Spec → Text → Text) :
    List (Spec × Trace n Text) → Trace n Text
  | [] => .ret []
  | (s,t) :: more => t.bind fun body =>
      (interpolate render more).bind fun tail => .ret (render s body ++ tail)

/-- Collect rendered fields, concatenate only on a normal exit. -/
def run : List Text → List (Spec × Trace n Text) → Trace n Text
  | acc,[] => .ret acc.reverse.flatten
  | acc,(s,t) :: more => t.bind fun body => run (emit s body :: acc) more

theorem suffix (fields : List (Spec × Trace n Text)) (acc : List Text) :
    run acc fields = (interpolate reference fields).bind
      (fun tail => .ret (acc.reverse.flatten ++ tail)) := by
  induction fields generalizing acc with
  | nil => simp [run,interpolate,Trace.bind]
  | cons field more ih =>
    obtain ⟨s,t⟩ := field
    simp only [run,interpolate,Trace.assoc,Trace.bind]
    apply congrArg (Trace.bind t)
    funext body
    rw [ih]
    simp [correct, List.reverse_cons,List.append_assoc]

theorem simulate (fields : List (Spec × Trace n Text)) :
    run [] fields = interpolate reference fields := by
  simpa [Trace.bind_ret] using suffix fields []

end Fresh.ScriptFormat
