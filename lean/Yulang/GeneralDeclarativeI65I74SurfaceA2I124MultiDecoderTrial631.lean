import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiFirstFieldTrial631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-! Isolated integration trial only. It never replaces decode2 or checkMulti.
The changed field-reader is used for both ordinary heads and where inputs. -/

private def headTokensTrial : List Char → Nat → List Char → List String → Option (List String)
  | [], 0, word, ws => some ((String.ofList word.reverse :: ws).reverse)
  | [], _+1, _, _ => none
  | c::cs, n, word, ws =>
    if c = '(' then headTokensTrial cs (n+1) (c::word) ws
    else if c = ')' then
      if n = 0 then none else headTokensTrial cs (n-1) (c::word) ws
    else if c = ' ' && n = 0 then
      headTokensTrial cs n [] (String.ofList word.reverse::ws)
    else headTokensTrial cs n (c::word) ws

private def parseHeadsTrial (s : String) : Option (List Pat) :=
  headTokensTrial s.toList 0 [] [] >>= List.mapM readFirstFieldTrial

private def parseBodyTrial (s : String) : Option (String × Body) := do
  let (n,b) ← splitFirst (← unframe s "    our x." "") " y = "
  return (← ident n,← parseBody b)

def parseWhereTrial (s : String) : Option Where2 := do
  let (n,ps) ← splitFirst (← unframe s "    where " ")") "("
  let n ← ident n
  let pts := splitAll ps ", "
  let ordinary := pts.takeWhile (fun x => !x.contains '=')
  let ow ← match pts.drop ordinary.length with
    | [] => some none
    | [p] => do
      let (nm,rr) ← split2 p " = "
      some (some (← ident nm,← parseRhs rr))
    | _ => none
  return ⟨n,← ordinary.mapM readFirstFieldTrial,ow⟩

def parseImplTrial (h : String) (body : List String) : Option Impl2 := do
  let (n,p) ← splitFirst (← unframe h "impl " (if body.isEmpty then "" else ":")) " "
  let ls := body.takeWhile (·.startsWith "    where ")
  let after := body.drop ls.length
  let os := after.takeWhile (·.startsWith "    type ")
  let b ← match after.drop os.length with
    | [] => some none
    | [s] => (parseBodyTrial s).map some
    | _ => none
  return ⟨← ident n,← parseHeadsTrial p,← ls.mapM parseWhereTrial,← os.mapM parseOut,b⟩

private def parseRowTrial (known : List String) (text : String) : Option Row2 := do
  let h::ls := splitAll text "\n" | none
  if declaresMulti text then (parseRole2 h ls).map .role
  else if implOfRole text known then (parseImplTrial h ls).map .impl
  else (parseDecl629 text).map .legacy

/-- Exactly the same top-level byte and respelling gates as the frozen
decoder, with an isolated trial row path. -/
def decodeTrial (bytes : ByteArray) : Option Source2 := do
  let text ← String.fromUTF8? bytes
  let blocks := splitAll (← unframe text "" "\n") "\n\n"
  let calls::recur::reverseDecls := blocks.reverse | none
  let [pd,co] := splitAll calls "\n" | none
  let .call producer ← parseCall pd | none
  let rows := reverseDecls.reverse
  let multiNames ← (rows.filter declaresMulti).mapM fun block => do
    let h::tail := splitAll block "\n" | none
    let r ← parseRole2 h tail
    return r.declaration.name
  let f : Source2 := ⟨← rows.mapM (parseRowTrial multiNames),← I121.parseRec recur,
    producer,← parseCall2 co⟩
  if f.emit == text then some f else none

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
