import Fresh.ScriptFieldHandler

/-! See script_rows/fields.rs. Packet 0 misses the prefix, packet 1
    lacks opt, packet 2 has opt = 7. The reply to emit binds opt. -/
namespace Fresh.Effect.Packet.FieldMatch.Examples
open ScriptRows ScriptRows.OpenRecord

def take : Key := ⟨0,0⟩
def emit : Key := ⟨1,0⟩

def packets : Store Bool Nat where
  required _ field := field
  read _ x field :=
    if field then some (if x == 0 then 0 else 1) else if x == 2 then some 7 else none
  present _ _ f h := by simp [h]

def flag : Field Bool Nat Nat := ⟨true,none,some (· == 1),fun env _ => env⟩
def opt : Field Bool Nat Nat := ⟨false,some (.send emit fun _ => 0),none,fun _ v => v⟩

def first : Arm Bool Nat Nat Nat Nat :=
  ⟨take,[flag,opt],none,.pure id,3⟩

def other : Arm Bool Nat Nat Nat Nat :=
  ⟨take,[],none,.pure fun _ => 99,4⟩

def test : Handler Bool Nat Nat Nat Nat :=
  ⟨packets,.send take id,.pure Prod.snd,[first,other],1,2,5⟩

def base : Context Nat := ⟨{},[],⟨[],[]⟩,[],0,5,0,5⟩
def keys (p : Handler Bool Nat Nat Nat Nat) :=
  p.operations [] base (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob)

theorem effects : keys test = some [emit] := by decide +kernel
theorem skip : test.run (n := 1) 0 = .ret 99 := by rfl
theorem present : test.run (n := 1) 2 = .ret 7 := by rfl
theorem twice :
    (test.run (n := 1) 1).handle (raw emit) (fun _ => true) .ret
      (fun _ k => (k 2).bind fun a => (k 3).bind fun b => .ret (a+b)) = .ret 5 := by rfl

def partialRead := { test with arms := [{ first with fields := [{opt with fallback := none}] }] }
theorem residual : keys partialRead = some [take] := by decide +kernel
theorem forwarded : partialRead.run (n := 1) 1 = .ask (raw take) 1 .ret := by rfl

def read := { test with arms := [{ first with fields := [{opt with fallback := none}] },other] }
theorem empty : keys read = some [] := by decide +kernel
theorem returns (x n : Nat) : ∃ v, read.run (n := n+1) x = .ret v :=
  read.closed [] base (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob)
    (fun _ => rfl) empty x

def shallow := { test with
  action := .bind (.send take id) (.send take Prod.snd)
  arms := [{ first with body := .resume id },other] }

theorem retained : take ∈ (keys shallow).getD [] := by decide +kernel
theorem next : shallow.run (n := 1) 2 = .ask (raw take) 7 .ret := by rfl

end Fresh.Effect.Packet.FieldMatch.Examples
