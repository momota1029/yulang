import SymbolicReceipt665

open Dots.I134.C665 Yulang.Effects

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def keyA : SourceEffect := ⟨⟨"entry.yu","E"⟩, ["Int"]⟩
def keyB : SourceEffect := ⟨⟨"entry.yu","E"⟩, ["Bool"]⟩
def env (x : Nat) : SourceEffects :=
  if x = 0 then [⟨keyA,[]⟩] else [⟨keyB,[]⟩]

def term : SourceExpr Nat :=
  .union (.residual [keyA] (.protect 3 allowNone (.var 0)))
    (.residual [keyA] (.var 0))

def shiftVar (x : Nat) : SourceExpr Nat :=
  if x = 0 then .union (.head keyA) (.var 1) else .var 0

def main : IO Unit := do
  let got := RowExpr.eval (packEnvironment env) (packExpr term)
  ensure "a shared variable can produce an unprotected and a protected occurrence in different positions"
    (decide (got = [packOccurrence ⟨keyA,[3]⟩]))
  let a := RowExpr.eval (packEnvironment env)
    (RowExpr.subst (fun x => packExpr (shiftVar x)) (packExpr term))
  let b := (RowExpr.eval env (RowExpr.subst shiftVar term)).map packOccurrence
  ensure "transport preserves substitution and both occurrences of the same variable"
    (decide (a = b))
  ensure "substitution leaves protected parameter instances and unhandled ordinary instance in order"
    (decide (a = [⟨keyA,[3]⟩,⟨keyB,[3]⟩,⟨keyB,[]⟩].map packOccurrence))
  ensure "a second scope release cannot stand in for the actual first activation"
    (decide (RowExpr.eval (packEnvironment env)
      (packExpr (.residual [keyA] (.release 9 (.protect 3 allowNone (.var 0)))))
        = [packOccurrence ⟨keyA,[3]⟩]))
