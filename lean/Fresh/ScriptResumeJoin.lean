import Fresh.Primitive
import Fresh.ScriptNestedFields

/-! §3.1, §5.2. Combine two already resolved operands, each of which
    may resume the raw action. The result retains both lower bounds.
    Numeric division contributes the additional lower bound rat. -/
namespace Fresh.Effect.Packet.FieldMatch.Combine
open ScriptRows ScriptRows.OpenRecord ScriptRows.Clauses

def result (division : Bool) (x y : Base.Mask) :=
  if division then Base.join (Base.join x y) (Base.principal .rat) else Base.join x y

/-- Characterization of the two operand edges and the division seed
    for arbitrary upper bounds, including bounds added by later uses. -/
theorem exact (division : Bool) (x y upper : Base.Mask) :
    Base.Sub (result division x y) upper ↔
      Base.Sub x upper ∧ Base.Sub y upper ∧
        (division = true → Base.Sub (Base.principal .rat) upper) := by
  cases division <;> simp [result,Base.join_le,and_assoc]

theorem closed {x y : Base.Mask} (hx : Base.Closed x) (hy : Base.Closed y) (d : Bool) :
    Base.Closed (result d x y) := by
  cases d
  · exact Base.closed_join hx hy
  · exact Base.closed_join (Base.closed_join hx hy) (Base.principal_closed .rat)

theorem integers : result true (Base.principal .int) (Base.principal .int) =
    Base.principal .rat := by
  funext b
  cases b <;> rfl

variable {A B : Type} {n : Nat}

def twice (f : A → A → B) : Term Nat A Nat B :=
  .bind (.resume id) (.bind (.resume Prod.fst) (.pure fun p => f p.1.2 p.2))

theorem calls (f : A → A → B) (k : Kont n A) (x : Nat) :
    (twice f).run k x = (k x).bind fun a => (k x).bind fun b => .ret (f a b) := rfl

theorem retained (f : A → A → B) (port : Nat) :
    (twice f).scan.sites port = [port] := rfl

namespace Examples
open Nested.Examples

def packets : Store (Option Unit) Nat :=
  Nested.store 0 (fun _ => false) (fun _ _ => false)
    (fun _ x => if x == 0 then none else some fun _ => some x)
    (by simp) (by simp)

def test : Handler (Option Unit) Nat Nat Nat Nat :=
  let x : Field Unit Nat Nat := ⟨(),none,none,fun _ v => v⟩
  ⟨packets,.send take id,.pure Prod.snd,
    [⟨take,Nested.fields [x],none,twice Nat.add,3⟩,⟨take,[],none,.pure fun _ => 50,4⟩],1,2,5⟩

def base : Context Nat := ⟨{},[],⟨[],[]⟩,[],0,5,0,5⟩

theorem effects :
    test.operations [] base (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob) =
      some [take] := by decide +kernel

theorem bound (n x : Nat) :
    (test.run (n := n+1) x).Fits (fun z => release z = raw take) (fun _ => True) := by
  have safe := test.bound (n := n) [] base (Form.empty (κ := Nat)) [] (.known [])
    (fun _ => .glob) (fun _ => rfl) effects x
  simpa using safe

theorem skip : test.run (n := 1) 0 = .ret 50 := rfl
theorem sum : test.run (n := 1) 3 = .ret 6 := rfl

end Examples
end Fresh.Effect.Packet.FieldMatch.Combine
