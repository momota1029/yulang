import Fresh.ScriptGuardSource

/-! Linear clauses from the resolved declaration. Evaluate them directly,
    before turning them into a nested table for the cost calculation. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Syntax
open Yulang.Directed Yulang.SignatureRequests Shots.Source

abbrev Clauses := List (Option Test × Last)
abbrev Action := Tree 1 sig Nat

def compile : Clauses → Program
  | [] => .miss
  | (none,b) :: _ => .total b
  | (some g,b) :: cs => .guard g b (compile cs)

def test (k : Bool → Action) : Test → Tree 1 sig Bool
  | .bit b => .pure b
  | .resume n => (k false).bind fun x => .pure (x == n)
  | .read => .request (raw .ask) () fun _ => .pure false

def body (k : Bool → Action) : Last → Action
  | .stop => .pure 4
  | .call => k true
  | .read => .request (raw .ask) () fun _ => k true

def select (k : Bool → Action) (miss : Action) : Clauses → Action
  | [] => miss
  | (none,b) :: _ => body k b
  | (some g,b) :: cs => (test k g).bind fun ok =>
      if ok then body k b else select k miss cs

def handle (cs : Clauses) : Action → Action
  | .pure x => .pure x
  | .request ⟨.ask,w⟩ p k => .request ⟨.ask,w⟩ p fun x => handle cs (k x)
  | .request ⟨.pick,w⟩ p k =>
    let again := fun x => handle cs (k x)
    if Capturable [.pick] (⟨.pick,w⟩ : Occurrence 1 Op)
    then select k (.request (raw .pick) p again) cs
    else .request ⟨.pick,w⟩ p again

theorem dispatch (cs : Clauses) (k again : Bool → Action) (miss : Action) :
    (compile cs).table.dispatch k again miss = select k miss cs := by
  have guard (g : Test) : g.part.work.eval k again = test k g := by
    cases g <;> rfl
  have last (b : Last) : b.part.work.eval k again = body k b := by
    cases b <;> simp [Last.part,Work.eval,body]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨_|g,b⟩ := c
    · exact last b
    simp only [compile,Program.table,Table.dispatch,ite_true,select,guard,last,ih]

theorem correct (cs : Clauses) (t : Action) :
    Effects.run (compile cs).search.handler t = handle cs t := by
  induction t with
  | pure => rfl
  | request o p k ih =>
    have keys : (compile cs).search.handler.keys = [.pick] := rfl
    obtain ⟨op,w⟩ := o
    cases op with
    | ask =>
      have skip : ¬Capturable [.pick] (⟨.ask,w⟩ : Occurrence 1 Op) := by
        simp [Capturable]
      simp only [Effects.run, keys, skip, ite_false,handle,ih]
    | pick =>
      by_cases h : Capturable [.pick] (⟨.pick,w⟩ : Occurrence 1 Op)
      · simp only [Effects.run,keys,h,ite_true,handle,ih]
        let again := fun b => handle cs (k b)
        exact (Table.correct k again (forward (sig := sig) Op.pick p) (compile cs).table).trans
          (by rw [forwarded]; exact dispatch cs k again _)
      · simp only [Effects.run,keys,h,ite_false,handle,ih]

def evaluate (cs : Clauses) (ops : List Op) (inner outer : Nat) :=
  observe inner outer (relay (handle cs (lower ops)))

theorem accepted (cs : Clauses) (ops : List Op) (visits : Nat)
    (input : min 2 (Effects.Source.picks ops) ≤ visits)
    (g : Graph) (steps : List (Nat × Nat)) (j : Nat)
    (ok : check g steps = true) (covers : limit (compile cs) ops visits ≤ solved g steps j)
    (inner outer : Nat) (read : Nat → Prop)
    (allowed : Accepts (read inner) (read outer) (solved g steps j))
    (ys : List Nat) (v : Nat) (result : evaluate cs ops inner outer = some (ys,v)) :
    (∀ x ∈ ys, read x) ∧ Possible g j (limit (compile cs) ops visits) := by
  apply Source.accepted _ ops visits input g steps j ok covers inner outer read allowed ys v
  rw [Source.execute,correct]
  exact result

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Syntax
