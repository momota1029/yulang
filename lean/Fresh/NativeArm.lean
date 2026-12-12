import Fresh.NativeExports
import Fresh.EffectStackJump

/-! Outer shallow operation arms. The argument of the pure recursive
    call is either the Boolean payload itself or an explicit two-way
    integer choice. Its result is tested directly or with isZero.
    Both branches resume exactly once, with different possible replies. -/
namespace Fresh.Mono.Native.Arm
open Fresh.Effect
open Branch.Regular.Nested.Args.Source
open Link Link.Rec Fresh.Interval

inductive Argument where
  | payload
  | choose (yes no : Int)

inductive Test where
  | boolean
  | zero

structure Rule (n : Nat) where
  mark : Mark n
  target : Nat
  argument : Argument
  test : Test
  yes : Nat
  no : Nat

variable {n : Nat}

def Rule.signature (a : Rule n) : Link.Signature :=
  ⟨match a.argument with | .payload => .bool | .choose .. => .int,
   match a.test with | .boolean => .bool | .zero => .int⟩

def Rule.input (a : Rule n) (b : Bool) : Value :=
  match a.argument with
  | .payload => .bit b
  | .choose l r => .num (if b then l else r)

def Rule.answer (a : Rule n) (v : Value) : Outcome Nat :=
  match a.test,v with
  | .boolean,.bit b => .ok (if b then a.yes else a.no)
  | .zero,.num i => .ok (if i = 0 then a.yes else a.no)
  | _,_ => .stuck

theorem Rule.argument_type (a : Rule n) (b) : a.signature.arg.Accepts (a.input b) := by
  cases eq : a.argument <;> simp [signature,input,eq,Scalar.Accepts]

theorem Rule.test_type (a : Rule n) (v) (ok : a.signature.out.Accepts v) :
    (a.answer v).Safe (fun _ => True) := by
  cases eq : a.test <;> cases v <;>
    simp_all [signature,answer,Scalar.Accepts,Outcome.Safe]

abbrev Rules (n : Nat) := List (Rule n)

def routes (rs : Rules n) : Route := rs.map fun a => (a.target,a.signature)

def lookup (rs : Rules n) (o : Mark n) :=
  rs.zipIdx.find? fun p => decide (p.1.mark = o)

abbrev Decide (n : Nat) := Mark n → Bool → Option (Outcome Nat)

def select (rs : Rules n) (call : Rule n → Nat → Value → Outcome Value) : Decide n :=
  fun o b => (lookup rs o).map fun (a,i) => (call a i (a.input b)).bind a.answer

def original (rs : Rules n) (ds : Definitions) (plan : Scc.Plan) (d : Nat) :=
  select rs fun a _ => ds.implementation plan d a.target

def loaded (rs : Rules n) (m : Dense) (d : Nat) :=
  select rs fun _ i => invoke m i d

theorem selection {ds : Definitions} {rs : Rules n} {plan ρ}
    (t : Typed ds (routes rs) plan ρ) (d) :
    let m := (exportsImage (assemble ds plan) (routes rs)).load
    loaded rs m d = original rs ds plan d ∧
      ∀ o b, original rs ds plan d o b ≠ some .stuck := by
  let m := (exportsImage (assemble ds plan) (routes rs)).load
  suffices h : ∀ o b, loaded rs m d o b = original rs ds plan d o b ∧
      original rs ds plan d o b ≠ some .stuck from
    ⟨funext fun o => funext fun b => (h o b).1,fun o b => (h o b).2⟩
  intro o b
  simp only [loaded,original,select]
  cases eq : lookup rs o with
  | none => simp
  | some a =>
    obtain ⟨a,i⟩ := a
    have hit : rs[i]? = some a := (List.mem_zipIdx_iff_getElem? (x := (a,i))).mp (List.mem_of_find?_eq_some eq)
    have pos : (routes rs)[i]? = some (a.target,a.signature) := by
      simp [routes,hit]
    obtain ⟨eq,safe⟩ := entry t pos d _ (a.argument_type b)
    simp only [Option.map_some,m,eq]
    refine ⟨trivial,?_⟩
    have clear := safe.bind (q := fun _ => True) (k := a.answer) a.test_type
    intro h
    rw [Option.some.inj h] at clear
    contradiction

end Fresh.Mono.Native.Arm
