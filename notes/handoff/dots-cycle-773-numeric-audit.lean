import Goal.Impl
import Lean

/- Run from goal/:
   lake env lean -j 1 --trust=0 -DwarningAsError=true NumericAudit773.lean > numeric-raw.tsv
   Keep the GOALDEF, NAT, and CALL lines. NAT includes literal 0 and 1 and
   generated matches, unlike the earlier thresholded scan. The closure
   follows executable Core definitions, not proofs or external library
   bodies; Goal declarations appearing in type annotations are included
   conservatively. -/

open Lean
set_option maxRecDepth 22000
set_option maxHeartbeats 140000000
set_option autoImplicit false
set_option warningAsError true

private partial def allConstants : Expr → NameSet → NameSet
  | .const n _, set => set.insert n
  | .app a b, set => allConstants b (allConstants a set)
  | .lam _ a b _, set | .forallE _ a b _, set => allConstants b (allConstants a set)
  | .letE _ a b c _, set => allConstants c (allConstants b (allConstants a set))
  | .mdata _ x,set | .proj _ _ x,set => allConstants x set
  | _,set => set

private partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | f :: rest =>
    if seen.contains f || !(f.toString.contains "Yulang.Goal") then closure env rest seen
    else
      let more := match env.find? f with
        | some (.defnInfo d) => (allConstants d.value {}).toList
        | _ => []
      closure env (more ++ rest) (seen.insert f)

private def splitParts (s : String) : List String := s.splitOn "."

private def compilerHelper (name : Name) : Bool :=
  let n := name.toString
  (splitParts n).any (fun p => p.startsWith "match_" || p.startsWith "_sparseCasesOn_" ||
    p == "ctorIdx" || p == "ctorElim" || p == "ctorElimType" || p.startsWith "match_on_" ||
    p.startsWith "noConfusion" || p == "elim" ||
    p == "brecOn" || p == "casesOn" || p == "_eq_1" || p == "_eq_2")

private def classificationKey (n : Name) : String :=
  if compilerHelper n then "compiler" else "definition"

/- Category c is by reviewed source site, not an arbitrary integer size.
   Review the printed REVIEW lines on every run: decide whether a new
   literal under a limit-taking or comparison operator is an actual cutoff.
   No claim that arbitrary semantic incompleteness is syntactically decidable. -/
private def literalCategory (name : Name) (context : String) : String :=
  let text := name.toString
  if text.endsWith ".GroundHorizon.uncertifiedDepths" then "c"
  else if compilerHelper name then "b"
  else if ["HAdd.hAdd","HSub.hSub","HMul.hMul","HDiv.hDiv","Max.max","Nat.below"].contains context then "a"
  else "b"

private def reviewContext (name : Name) (n : Nat) (context : String) : Bool :=
  !compilerHelper name && !context.startsWith "instOfNat" &&
    (n ≥ 3 || ["LE.le","LT.lt","GE.ge","Nat.decLe","Nat.decLt","Nat.ble","List.take","Array.extract",
      "Min.min","List.range","List.replicate","List.cons","HDiv.hDiv","HMod.hMod"].contains context ||
      context.contains "fuel" || context.contains "budget" || context.contains "cutoff" ||
      context.contains "ounded" || context.contains "horizon" )

private def histogram (xs : List Nat) : String :=
  let distinct := xs.mergeSort (fun a b => a ≤ b) |>.eraseDups
  String.intercalate "," (distinct.map fun x => s!"{x}:{(xs.filter (· == x)).length}")

private def operator (e : Expr) (outer : String) : String :=
  match e.getAppFn with
  | .const name _ =>
    let token := name.toString
    if token.startsWith "OfNat." || token.startsWith "Nat.instOfNat" then outer else token
  | .lam name _ _ _ => "lambda:" ++ name.toString
  | .bvar _ => "bound-application"
  | _ => outer

private partial def numericTree (e : Expr) (path context : String) (out : Array (Nat × String × String)) :
    Array (Nat × String × String) :=
  match e with
  | .lit (.natVal n) => out.push (n,path,context)
  | .app a b => numericTree b (path ++ "a") (operator a context)
      (numericTree a (path ++ "f") context out)
  | .lam _ a b _ | .forallE _ a b _ =>
    numericTree b (path ++ "b") context (numericTree a (path ++ "t") "binder-type" out)
  | .letE n a b c _ =>
    numericTree c (path ++ "b") context
      (numericTree b (path ++ "v") ("let:" ++ n.toString)
        (numericTree a (path ++ "t") "let-type" out))
  | .mdata _ x | .proj _ _ x => numericTree x (path ++ "p") context out
  | _ => out

elab "#auditYulangNumerics" : command => do
  let env ← getEnv
  let reachable := closure env ["Yulang.Goal.Impl.infer".toName] {}
  let names := reachable.toList.mergeSort (fun a b => a.toString ≤ b.toString)
  let mut lines : Array String := #[s!"CLOSURE\t{names.length}"]
  for name in names do
    match env.find? name with
    | some (.defnInfo d) =>
      let nums := numericTree d.value "" "body" #[]
      lines := lines.push s!"GOALDEF\t{name}\t{classificationKey name}\t{nums.size}"
      for (n,path,ctx) in nums do
        let label := literalCategory name ctx
        lines := lines.push s!"NAT\t{name}\t{classificationKey name}\t{n}\t{path}\t{ctx}\t{label}"
        if reviewContext name n ctx then
          lines := lines.push s!"REVIEW\t{name}\t{n}\t{path}\t{ctx}\t{label}"
      for label in ["a","b","c"] do
        let inside := nums.toList.filterMap (fun (n,_,ctx) =>
          if literalCategory name ctx == label then some n else none)
        if !inside.isEmpty then
          lines := lines.push s!"LEDGER\t{name}\t{label}\t{inside.length}\t{histogram inside}"
      for callee in (allConstants d.value {}).toList.mergeSort (fun a b => a.toString ≤ b.toString) do
        if reachable.contains callee then
          lines := lines.push s!"CALL\t{name}\t{callee}"
    | _ => pure ()
  liftM <| IO.println (String.intercalate "\n" lines.toList)

#auditYulangNumerics
