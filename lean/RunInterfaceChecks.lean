import Yulang.DemandInterface
import Yulang.DemandDagMethod

/-!
Differential checks for reusable open forms. The reference compiles
whole expressions with the skipping method, closes each captured binding
and tries a finite row pool. A pending reference is reported separately.
The graph and the previous tree summarize each supplier before trying the
targets. Compare the direct, least-input and open symbolic routes as well.
-/

open Yulang
open Demand RecursiveEffects SignedStructural
open Inference (Comp)

private abbrev M := model 2 Nat
private abbrev C := Comp M
private abbrev T := Ty 2 Nat
private abbrev R := Directed.Row 2 Nat
private abbrev E := Expr Nat Nat (Fin 2)

private def int : T := .base .int
private def str : T := .base .str
private def boolean : T := .base .bool

private def sig : Nat → Signature M Nat
  | 0 => ⟨0, [], int, str⟩
  | _ => ⟨1, [2], boolean, int⟩

private def raw : R := [Directed.raw 0]
private def extra : R := [Directed.raw 1, Directed.raw 2]
private def above : R := raw.map (Directed.protect 0 Directed.allowNone)
private def below : R := raw.map (Directed.release 0 Directed.allowNone)
private def wide : R := raw ++ extra ++ above ++ below

private def environments : List (List C) :=
  [[(int, []), (.arrow int [] str [], [])],
   [(boolean, below), (.arrow int raw str extra, raw)]]

-- The innermost input is at index zero. The other end of the spine,
-- both captures, and the middle input can all appear in the same body.
private def bodies (n : Nat) : List (String × E) :=
  let x : E := .var 0
  let y : E := .var (n-1)
  let z : E := .var (n/2)
  let cap : E := .var n
  let call := fun a : E => Expr.app (.var (n+1)) a
  let up := fun a : E => Expr.boundary (.protect 0 Directed.allowNone) a
  let down := fun a : E => Expr.boundary (.release 0 Directed.allowNone) a
  let resume := fun a : E => Expr.app (.var 1) a
  [("identity", x), ("literal", .lit .int), ("empty", .emptyRecord),
    ("pair", .pair x y), ("repeat", .pair x x), ("project", .fst (.pair x y)),
    ("projectRequest", .snd (.pair (.request 0 x) z)), ("tag", .variant 3 x),
    ("tagPair", .variant 3 (.pair x cap)), ("choice", .branch z x y),
    ("choiceCapture", .branch (.lit .bool) cap x),
    ("badGuard", .branch (.lit .str) x y), ("capturedCall", call x),
    ("callInPair", .pair (call x) y), ("request", .request 0 x),
    ("requestExtra", .request 1 z), ("protect", up x), ("release", down x),
    ("cancel", up (down y)), ("twoScopes", up (.boundary (.release 1 (· == 1)) x)),
    ("mask", .handler 0 x (.var 0) (.var 0)),
    ("maskedRequest", .handler 0 (.request 0 x) (.var 0) (.lit .str)),
    ("blockedMask", .handler 0 (up x) (.var 0) (.lit .int)),
    ("resume", .handler 0 x (.var 0) (resume (.lit .str))),
    ("resumeInput", .handler 0 y (.var 0) (resume (.var 2))),
    ("badResume", .handler 0 x (.var 0) (resume (.lit .int))),
    ("let", .letE y (.pair (.var 0) (.var 1))),
    ("letRequest", .letE (.request 0 x) (.var 0)),
    ("letDiscard", .letE y (.lit .int)),
    ("beta", .app (.lam (.pair (.var 0) (.var 1))) y),
    ("betaDiscard", .app (.lam (.lit .int)) y),
    ("betaBad", .app (.lam (.lit .int)) (.request 0 (.lit .str)))]

-- The old constructor only exposed leaves through a binder. Exercise
-- compound data, latent effects and resumption, including invalid guards.
private def compound (n : Nat) : List (String × E) :=
  let x : E := .var 0
  let y : E := .var (n-1)
  let xy := Expr.pair x y
  let choice := Expr.branch (.lit .bool) x y
  let first := Expr.fst (Expr.var 0 : E)
  let second := Expr.snd (Expr.var 0 : E)
  let resume : E := .app (.var 1) (.lit .str)
  let copies : E := .pair (.var 0) (.var 0)
  let mix : E := .branch (.lit .bool) (.var 0) (.var 1)
  [("letPair", .letE xy (.var 0)), ("letTag", .letE (.variant 3 x) (.var 0)),
   ("chooseTwice", .letE choice copies), ("betaPair", .app (.lam (.var 0)) xy),
   ("betaBoundary", .app (.lam copies) (.boundary (.release 0 Directed.allowNone) y)),
   ("handlerPair", .handler 0 xy (.var 0) resume),
   ("handlerChoice", .handler 0 choice (.var 0) resume),
   ("handlerRequest", .handler 0 (.request 0 x) (.var 0) resume),
   ("badChoice", .letE (.branch (.lit .str) xy xy) (.var 0)),
   ("samePair", .branch (.lit .bool) xy xy),
   ("combine", .letE choice (.letE mix mix)),
   ("invalidPayload", .letE xy (.request 0 (.var 0))),
   ("left", .letE xy first), ("right", .letE xy second),
   ("swap", .letE xy (.pair second first)),
   ("betaLeft", .app (.lam first) xy)]

-- Vary widths, signed balances, branch correlations and each argument's
-- row. All outer computation rows are empty, as for the supplier itself.
private def targetsFor (n : Nat) : List T :=
  let curve := fun (input : Nat → C) (out : C) =>
    ((List.range n).foldl (fun b i => ((Comp.arrow M (input i) b, []) : C)) out).1
  let arr := fun (a : T) (r : R) (b : T) (u : R) => curve (fun _ => (a,r)) (b,u)
  let a := arr int [] int []
  let b := arr str [] str []
  let c := arr int [] str []
  let d := arr str [] int []
  let ix := fun i => if i == 0 then (int, raw) else (boolean, extra)
  let iy := fun i => if i == 1 then (boolean, []) else (int, [])
  [a, b, c, d, arr boolean [] boolean [], arr int [] .top [],
   arr int raw int [], arr int raw int raw, arr int raw int above,
   arr int raw int below, arr int above int [], arr int below int [],
   arr int above int raw, arr int below int raw,
   arr int [] str raw, arr int [] str (raw ++ extra),
   arr boolean [] int extra, arr boolean [] int [Directed.raw 1],
   arr int [] (.pair int int) [], arr int [] (.variant 3 int) [],
   arr int [] (.variant 3 (.pair int int)) [], arr int [] .emptyRecord [],
   arr int [] (.union (.pair int str) (.pair int int)) wide,
   arr int [] (.inter (.variant 3 .top) (.variant 3 int)) wide,
   arr int [] (.union int boolean) wide, arr str [] (.union int str) wide,
   curve ix (.pair int boolean, wide), curve ix (.pair boolean int, wide),
   curve iy (.union int boolean, []), curve iy (.top, wide),
   arr .bottom [] .top wide, .inter a b, .union c b,
   .inter (.union a b) (.union c d), .union (.inter a b) c, .top]

private def reference (caps : List C) (e : E) (t : T) : Option Bool :=
  let plan := compile sig .full e (caps.map some) (t, [])
  let closed := caps.foldl (fun acc c => Plan.under c acc) plan
  (closed.solve [(.top, wide), (.top, [])]).decided

private def integrated (caps : List C) (e : E) (t : T) : Option Bool :=
  let plan := compileWith sig .full (Interface.Dag.method sig .full ⟨8, none⟩) e (caps.map some) (t, [])
  let closed := caps.foldl (fun acc c => Plan.under c acc) plan
  (closed.solve [(.top, wide), (.top, [])]).decided

private structure Counts where
  yes : Nat := 0
  no : Nat := 0
  pending : Nat := 0

private def Counts.check (r : Counts) (label : String) (expected : Option Bool) (got : Bool) :
    IO Counts := do
  match expected with
  | none => return {r with pending := r.pending + 1}
  | some value =>
    unless value == got do
      throw (IO.userError s!"{label} reference={value} summary={got}")
    if got then return {r with yes := r.yes + 1}
    else return {r with no := r.no + 1}

private def Counts.report (r : Counts) (name : String) : IO Unit := do
  unless r.yes > 0 && r.no > 0 do throw (IO.userError s!"one-sided checks for {name}")
  IO.println s!"{name} compared={r.yes+r.no} accepted={r.yes} rejected={r.no} referencePending={r.pending}"

private def twice (a b : T) : Plan C :=
  .joint (.require 0 (a, [])) (.require 0 (b, []))

def main : IO Unit := do
  let limit : Symbolic.Limits := ⟨8, none⟩
  let copies : E := .pair (.var 0) (.var 0)
  let mut single : Counts := {}
  let mut shared : Counts := {}
  let mut fresh : Counts := {}
  let mut forked : Counts := {}
  let mut separated := 0
  let mut suppliers := 0
  let mut prior := 0
  for n in [1, 2, 3] do
    let goals := targetsFor n
    for (caps, env) in environments.zipIdx do
      for (name, e) in bodies n ++ compound n do
        let body := Spine.lams (n-1) e
        let supplier := Expr.lam body
        let site := s!"arity={n} env={env} body={name}"
        let old := Interface.summarize sig body (caps.map some)
        if old.isSome then prior := prior + 1
        else if (bodies n).any (fun x => x.1 == name) then
          throw (IO.userError s!"{site} missing prior summary")
        let some form := Interface.Dag.summarize sig body (caps.map some)
          | throw (IO.userError s!"{site} no summary")
        suppliers := suppliers + 1
        let prepared := form.prepare none
        for (a, i) in goals.zipIdx do
          let b := goals[(i+1) % goals.length]?.getD .top
          let c := goals[(i+7) % goals.length]?.getD .top
          let id := s!"{site} target={i}"
          let some first := prepared.answer (a, [])
            | throw (IO.userError s!"{id} pending instance")
          let some second := prepared.answer (b, [])
            | throw (IO.userError s!"{id} pending second instance")
          unless form.check limit (.require 0 (a, [])) == some first do
            throw (IO.userError s!"{id} single-use paths disagree")
          unless form.many none (.atom (a, [])) == some first do
            throw (IO.userError s!"{id} specialization and existential projection disagree")
          let some (projected, _) := form.graph.shared (.atom (a, []))
            | throw (IO.userError s!"{id} missing open projection")
          unless Interface.Dag.decide none projected == some first do
            throw (IO.userError s!"{id} open and fixed assignments disagree")
          if let some earlier := old then
            unless earlier.single none (a, []) == some first do
              throw (IO.userError s!"{id} prior direct answer")
            unless earlier.form.answer none (.atom (a, [])) == some first do
              throw (IO.userError s!"{id} prior symbolic projection")
          single ← single.check id (reference caps supplier a) first
          let some joint := form.check limit (twice a b)
            | throw (IO.userError s!"{id} pending shared use")
          let independent := first && second
          let same := reference caps (.app (.lam copies) supplier) (.pair a b)
          let poly := reference caps (.letE supplier copies) (.pair a b)
          unless integrated caps (.letE supplier copies) (.pair a b) == some independent do
            throw (IO.userError s!"{id} independent compilation")
          shared ← shared.check s!"{id} shared" same joint
          fresh ← fresh.check s!"{id} independent" poly independent
          if same == some false && poly == some true then separated := separated + 1
          let some fork := form.check limit (.fork fun side =>
              if side then twice a b else twice c c)
            | throw (IO.userError s!"{id} pending disjunction")
          let alt := reference caps (.app (.lam copies) supplier) (.union (.pair a b) (.pair c c))
          forked ← forked.check s!"{id} fork" alt fork
  single.report "single"
  shared.report "shared"
  fresh.report "independent"
  forked.report "disjunction"
  unless separated > 0 do throw (IO.userError "shared and fresh results never differed")
  IO.println s!"suppliers={suppliers} oldSummaries={prior} independentOnly={separated}"
