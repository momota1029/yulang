import Yulang.OpenSolver

/-!
The oracle substitutes into the original inequalities and invokes the
reference rule search. Each returned assignment is checked directly.
Finite enumeration can disprove a rejection or lower bound, but absence
of a sample never justifies a rejection.
-/

namespace Yulang.OpenGraph.CrossCheck

open Inference SignedStructural TypeConstraintGraph

private abbrev T := TyTerm (Fin 2)
private abbrev G := Ty 2 Nat
private abbrev R := Directed.Row 2 Nat
private abbrev V := Fin 2 → G

private def two {α : Type} (x y : α) (i : Fin 2) := if i = 0 then x else y

private def plus : R := [⟨7, fun i => if i = 0 then 1 else -1⟩]
private def minus : R := [⟨7, fun i => if i = 0 then -1 else 1⟩]

private def samples : List V :=
  let int : G := .base .int
  let str : G := .base .str
  let values : List G := [.bottom, .top, int, str]
  let pair : G := .pair int str
  let tag : G := .variant 2 int
  let recd : G := .record 1 int (.record 1 str .emptyRecord)
  let fn : G := .arrow int plus str minus
  (values.flatMap fun x => values.map (two x)) ++
    [two pair tag, two tag pair, two recd .emptyRecord, two int recd,
     two int fn, two (.arrow fn [] str plus) fn,
     two (.union int str) .top, two .bottom (.inter int str)]

private def terms : List T :=
  let x : T := .var 0
  let y : T := .var 1
  let i : T := .base .int
  let s : T := .base .str
  let f : T := .arrow x (.var 0) y (.var 1)
  let g : T := .arrow y (.var 1) x (.var 0)
  [x, y, i, s, .bottom, .top, .union x y, .inter y x, .pair x y, .pair i y,
   .variant 2 x, .variant 3 y, .record 1 x y, .record 1 i (.record 1 y .emptyRecord),
   .record 1 y .emptyRecord, .record 1 i .emptyRecord, f, g, .arrow i (.var 0) s (.var 1),
   .arrow i (.var 1) s (.var 0), .arrow f .empty x (.join (.var 1) (.var 0)), .arrow g (.var 1) y (.var 0),
   .union f g, .inter g f]

private def sub (x y : G) := StructuralDecisions.check StructuralDecisions.signedRowCheck x y

private def oracle (r : Fin 2 → R) (p : Problem 2) (v : V) : Bool :=
  let eval := TypeConstraintGraph.evaluate (model 2 Nat) r v
  p.all fun (x, y) => sub (eval x) (eval y)

private def below (v w : V) := sub (v 0) (w 0) && sub (v 1) (w 1)

/-- Control for the same solver with necessary bounds from guards omitted. -/
private def flatOnly : Tree 2 → List (Job 2) → List (Job 2)
  | .done, acc | .rows _, acc => acc
  | .block j, acc => j :: acc
  | .both a b, acc => flatOnly a (flatOnly b acc)

private def control (r : Fin 2 → R) (t : Tree 2) : Answer 2 2 Nat :=
  let s := { t.plan with bounds := (flatOnly t []).filter Job.flat }
  s.solve r (by intro j h; exact (List.mem_filter.mp h).2)

def checks : IO Unit := do
  let mut initial := 0
  let mut solved := 0
  let mut rejected := 0
  let mut residual := 0
  let mut tested := 0
  let mut witnesses := 0
  let mut openWitnesses := 0
  for a in terms, i in [:terms.length] do
    for b in terms, j in [:terms.length] do
      -- Rotate the fixed row interpretation across ordered endpoint pairs.
      let r := match (i * 2 + j) % 3 with
        | 0 => two [] []
        | 1 => two plus minus
        | _ => two (plus ++ minus) plus
      let bound : T := if (i + j) % 3 = 0 then .var 0 else .union a b
      let mixed : Problem 2 :=
        [(.base .int, .var 0), (.var 0, .var 1), (a, b), (.var 1, bound)]
      let extra := if (i + j) % 4 = 1 then [mixed] else []
      for p in [(a, b)] :: extra do
        let id := solved + rejected + residual
        let tree := OpenGraph.compile p
        let answer := solveOpen r p
        match control r tree, answer with
        | .residual _, _ => initial := initial + 1
        | .solved _, .solved _ | .unsat, .unsat => pure ()
        | _, _ => throw <| IO.userError s!"lost a decision in system {id}"
        match answer with
        | .solved v =>
          unless oracle r p v && tree.check r v do
            throw <| IO.userError s!"invalid solution in system {id}"
          solved := solved + 1
        | .unsat => rejected := rejected + 1
        | .residual v =>
          if oracle r p v || tree.check r v || completeFragment p then
            throw <| IO.userError s!"invalid residual in system {id}"
          residual := residual + 1
        for w in samples do
          let sat := oracle r p w
          unless tree.check r w == sat do
            throw <| IO.userError s!"tree disagrees in system {id}, sample {tested}"
          if sat then
            witnesses := witnesses + 1
            match answer with
            | .unsat => throw <| IO.userError s!"rejected witness in system {id}, sample {tested}"
            | .solved v | .residual v =>
              unless below v w do
                throw <| IO.userError s!"bad lower bound in system {id}, sample {tested}"
            if let .residual _ := answer then openWitnesses := openWitnesses + 1
          tested := tested + 1
  unless solved > 0 && rejected > 0 && residual > 0 && openWitnesses > 0 do
    throw <| IO.userError "missing open solver coverage"
  IO.println s!"without necessary bounds residual={initial}"
  IO.println s!"solved={solved} unsat={rejected} residual={residual}"
  IO.println s!"valuations={tested} witnesses={witnesses} residualWitnesses={openWitnesses}"

end Yulang.OpenGraph.CrossCheck

def main : IO Unit := Yulang.OpenGraph.CrossCheck.checks
