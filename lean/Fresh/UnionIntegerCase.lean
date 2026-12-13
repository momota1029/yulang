import Fresh.IntegerCoverage
import Fresh.UnionAgain
import Fresh.UnionPrecision

/-! Integer patterns on a resolved argument. The only copy sorted for
    coverage contains spans, never the source expressions or guards. -/
namespace Fresh.Interval.UnionFlow.Again.Integer

def inside (r : IntegerCoverage.Span) (x : Int) : Bool :=
  r.lo.all (fun a => !(decide (x < a))) && r.hi.all (fun b => !(decide (b < x)))

theorem inside_iff (r x) : inside r x = true ↔ IntegerCoverage.Within r x := by
  obtain ⟨lo,hi⟩ := r
  cases lo <;> cases hi <;> simp [inside,IntegerCoverage.Within,IntegerCoverage.Above,Int.not_lt]

/-- Require an integer at the match site, even when a recursive call
    would otherwise promote the comparison to rational or float. -/
def test (param n : Nat) (r : IntegerCoverage.Span) : Expr :=
  let endTest := match r.hi with
    | none => Expr.lit (n+4) (.bit true)
    | some b => Expr.branch (n+4) (.binary (n+5)
        .greater (.ascribe (n+12) [.int] (.read param)) (.lit (n+6) (.num b)))
        (.lit (n+7) (.bit false)) (.lit (n+8) (.bit true))
  match r.lo with
  | none => endTest
  | some a => Expr.branch n (.binary (n+1)
      .less (.ascribe (n+13) [.int] (.read param)) (.lit (n+2) (.num a)))
      (.lit (n+3) (.bit false)) endTest

/-- A nontrivial span constrains the argument itself. No choice of
    numeric precision in this SCC can bypass the integer coverage check. -/
theorem integer_input (q : Precision.Assignment) (use s ns param n r)
    (bounded : r.lo ≠ none ∨ r.hi ≠ none)
    (ok : Typed use s ns (Precision.rewrite q (test param n r))) :
    Sub (s param) (atom .int) := by
  have bound : Sub (admitted [.int]) (atom .int) := by
    intro a
    unfold admitted atom
    cases a <;> decide
  suffices h : Sub (s param) (admitted [.int]) from fun a ha => bound a (h a ha)
  obtain ⟨lo,hi⟩ := r
  cases lo with
  | some _ => exact ok.1.1.2.1
  | none =>
    cases hi with
    | some _ => exact ok.1.1.2.1
    | none => simp at bounded

theorem test_eq (f s param n r x) (h : s param = Value.num x) :
    eval f s (test param n r) = .ok (.bit (inside r x)) := by
  obtain ⟨lo,hi⟩ := r
  have exactInt : (castTo [.int]).run (.num x) = .num x := by rfl
  cases lo with
  | none =>
    cases hi with
    | none => rfl
    | some b =>
      simp only [test,inside,eval,Outcome.bind,binary,h,Option.all,exactInt]
      cases decide (b < x) <;> rfl
  | some a =>
    cases hi with
    | none =>
      simp only [test,inside,eval,Outcome.bind,binary,h,Option.all,exactInt]
      cases decide (x < a) <;> rfl
    | some b =>
      simp only [test,inside,eval,Outcome.bind,binary,h,Option.all,exactInt]
      cases decide (x < a) <;> cases decide (b < x) <;> rfl

structure Arm where
  base : Nat
  span : IntegerCoverage.Span
  guard : Option Expr
  body : Tree

def Arm.row (a : Arm) : IntegerCoverage.Row := ⟨a.span,a.guard.isSome⟩

def Arm.gate (a : Arm) (param : Nat) : Test :=
  let p := test param a.base a.span
  match a.guard with
  | none => .plain p
  | some g => .guarded (a.base+9) (a.base+10) p g

def accept (f : Runner) (s : Store) (x : Int) (a : Arm) : Outcome :=
  if inside a.span x then
    match a.guard with
    | none => .ok (.bit true)
    | some g => eval f s g
  else .ok (.bit false)

theorem gate_eq (a : Arm) (f s param x) (h : s param = Value.num x) :
    (a.gate param).evaluate f s = accept f s x a := by
  unfold Arm.gate accept
  cases a.guard <;> simp only [Test.evaluate,test_eq f s param _ _ _ h] <;>
    cases inside a.span x <;> rfl

/-- None means fallthrough. It is distinct from abort and timeout. -/
def first (owner : Nat) (f : Runner) (s : Store) (x : Int) : List Arm → Option Outcome
  | [] => none
  | a :: rest =>
    match accept f s x a with
    | .ok (.bit true) => some (a.body.evaluate owner f s)
    | .ok (.bit false) => first owner f s x rest
    | .ok _ => some .stuck
    | failure => some failure

def lower (param dead : Nat) : List Arm → Tree
  | [] => .term (.abort dead (.lit (dead+1) (.text "unreachable case")))
  | a :: rest =>
    .arm (a.base+11) (a.gate param) a.body (lower param dead rest)

def exhaustive (arms : List Arm) := (IntegerCoverage.check (arms.map Arm.row)).1

theorem exhaustive_iff (arms) : exhaustive arms = true ↔
    ∀ x, ∃ a ∈ arms, a.guard = none ∧ IntegerCoverage.Within a.span x := by
  rw [exhaustive,IntegerCoverage.exact_coverage]
  simp only [List.mem_map]
  constructor
  · intro h x
    obtain ⟨_,⟨a,m,rfl⟩,g,fit⟩ := h x
    exact ⟨a,m,by simpa [Arm.row] using g,fit⟩
  · intro h x
    obtain ⟨a,m,g,fit⟩ := h x
    exact ⟨_,⟨a,m,rfl⟩,by simp [Arm.row,g],fit⟩

theorem found (owner f s x arms)
    (total : ∃ a ∈ arms, a.guard = none ∧ IntegerCoverage.Within a.span x) :
    (first owner f s x arms).isSome := by
  induction arms with
  | nil => simp at total
  | cons a rest ih =>
    rw [first]
    split
    · rfl
    next miss =>
      apply ih
      obtain ⟨b,mem,g,hit⟩ := total
      rcases List.mem_cons.mp mem with rfl|m
      · simp [accept,(inside_iff ..).mpr hit,g] at miss
      · exact ⟨b,m,g,hit⟩
    all_goals rfl

theorem selected (owner f s param dead x arms) (h : s param = Value.num x) {out}
    (chosen : first owner f s x arms = some out) :
    (lower param dead arms).evaluate owner f s = out := by
  induction arms with
  | nil => contradiction
  | cons a rest ih =>
    rw [lower,Tree.evaluate,gate_eq a f s param x h]
    rw [first] at chosen
    cases eq : accept f s x a with
    | ok v =>
      cases v with
      | bit b => cases b <;> simp only [eq,Option.some.injEq] at chosen
                 · exact ih chosen
                 · exact chosen
      | _ => simp only [eq,Option.some.injEq] at chosen; exact chosen
    | _ => simp only [eq,Option.some.injEq] at chosen; exact chosen

theorem no_fallthrough (owner f s param dead x arms) (h : s param = Value.num x)
    (total : exhaustive arms = true) :
    first owner f s x arms = some ((lower param dead arms).evaluate owner f s) := by
  obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp
    (found owner f s x arms ((exhaustive_iff arms).mp total x))
  rw [selected owner f s param dead x arms h ok,ok]

structure Block where
  param : Nat
  dead : Nat
  arms : List Arm

structure Program where
  names : List Nat
  code : Nat → Block

namespace Program
variable (p : Program)

def source : Source where
  names := p.names
  decl := fun i =>
    let d := p.code i
    ⟨d.param, lower d.param d.dead d.arms⟩

def Total := ∀ i ∈ p.names, ∀ x, ∃ a ∈ (p.code i).arms,
  a.guard = none ∧ IntegerCoverage.Within a.span x

def valid := p.names.all fun i => exhaustive (p.code i).arms

theorem valid_iff : p.valid = true ↔ p.Total := by
  simp only [valid,List.all_eq_true,exhaustive_iff,Total]

def compile := if p.valid then some p.source.compile else none

theorem complete :
    (∃ r file, p.compile = some r ∧ r.packed = some file) ↔
    p.Total ∧ p.source.Closed ∧ ∃ rel, p.source.Solution rel := by
  rw [← p.valid_iff,← p.source.end_to_end.success,compile]
  split <;> simp [*]

/-- The first matching source row explains an actual entry result, with
    its recursive calls made against the entire collection. -/
theorem execute {r image i e} (built : p.compile = some r)
    (loaded : r.image = some image) (iMem : i ∈ p.names)
    (hit : (Specialize.load image).read (Specialize.key i .int) = some e) (n x) :
    first i (p.source.execute n) (fun _ => .num x) x (p.code i).arms =
      some (Specialize.Frame.runImage (Specialize.load image) (n+1)
        (Specialize.key i .int) (.num x)) := by
  unfold compile at built
  split at built
  next ok =>
    cases built
    rw [(p.source.end_to_end.run image loaded i .int e hit (n+1) (.num x) rfl).1,Source.execute]
    exact no_fallthrough i _ (fun _ => .num x) (p.code i).param (p.code i).dead x _ rfl
      ((exhaustive_iff _).mpr ((p.valid_iff.mp ok) i iMem))
  contradiction

end Program
end Fresh.Interval.UnionFlow.Again.Integer
