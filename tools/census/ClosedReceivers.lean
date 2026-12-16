import Yulang.PackedReceivers

/-! Compare a graph containing a closed subtree and a free argument with
the public schemes inferred by the normal CLI. Include independent uses
of the same function, once with a leaf and once with a group. -/
open Yulang.UnifiedInference.QualifiedExecution.Receivers
open Yulang.Roles (Term)

private def tree (shared : Bool) : Nat → List Node
  | 0 => [.nominal 0 []]
  | d+1 =>
    let t := tree shared d
    if shared then .nominal 1 [0,0] :: t
    else .nominal 1 [0,t.length] :: (t ++ t)

private def chain (left : Bool) : Nat → List Node
  | 0 => [.nominal 0 []]
  | d+1 => .nominal 1 (if left then [0,d] else [d,0]) :: chain left d

private def graph (swap : Bool) (t : List Node) : List Node :=
  .nominal 1 (if swap then [1,0] else [0,1]) :: .input 0 :: .alias 0 :: t

private def source (nodes : List Node) : Option String := do
  let mut text := "struct leaf {v:int}\nstruct group 'a 'b {left:'a,right:'b}\nour build x =\n"
  let mut names : List String := []
  for node in nodes.reverse, i in [:nodes.length] do
    let rhs ← match node with
      | .input 0 => pure "x"
      | .alias i => names[i]?
      | .nominal 0 [] => pure "leaf {v:1}"
      | .nominal 1 [a,b] => do
        pure <| "group {left:" ++ (← names[a]?) ++ ",right:" ++ (← names[b]?) ++ "}"
      | _ => none
    let key := s!"n{i}"
    names := key :: names
    text := text ++ s!"    my {key} = {rhs}\n"
  return text ++ "    " ++ (← names.head?) ++
    "\nour one () = build (leaf {v:1})\nour two () = build (group {left:leaf {v:1},right:leaf {v:2}})\n"

private def render : Term → Option String
  | .var 0 => some "'a"
  | .app 0 [] => some "leaf"
  | .app 1 [a,b] => do return "group(" ++ (← render a) ++ ", " ++ (← render b) ++ ")"
  | _ => none

private def expected (nodes : List Node) : Option String := do
  let some (c :: param :: closed :: _) := build nodes | none
  guard (!c.closed && closed.closed)
  let leaf := Term.app 0 []
  let pair := Term.app 1 [leaf,leaf]
  let .nominal 1 [l,r] :: _ := nodes | none
  let specialize := fun (arg : Term) => do
    let σ := fun _ => arg
    let a := param.openAt σ
    let [b] := Packed.reopen (closed.openAt σ) | none
    let output := Term.app 1 [← [a,b][l]?, ← [a,b][r]?]
    guard (output == c.term.subst σ)
    render output
  return "build: 'a -> " ++ (← render c.term) ++
    "\none: () -> " ++ (← specialize leaf) ++
    "\ntwo: () -> " ++ (← specialize pair) ++ "\n"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a release CLI path")
  IO.println "shape,swap,depth,nodes,scheme_bytes"
  IO.FS.withTempDir fun dir => do
    let file := dir / "tree.yu"
    for shape in ["balanced","shared","left","right"] do
      for swap in [false,true] do
        let skew := shape == "left" || shape == "right"
        for depth in (if skew then [65,128,257] else [0,1,4,7,9]) do
          let t := if skew then chain (shape == "left") depth else tree (shape == "shared") depth
          let nodes := graph swap t
          let some program := source nodes | throw (IO.userError "invalid node")
          let some want := expected nodes | throw (IO.userError "invalid receiver graph")
          IO.FS.writeFile file program
          let got ← IO.Process.output {cmd := cli, args := #["check","--types-full",file.toString]}
          unless got.exitCode == 0 && got.stdout == want && got.stderr.isEmpty do
            throw (IO.userError s!"{shape} {swap} {depth} {got.stdout.take 160} {got.stderr.take 160}")
          IO.println s!"{shape},{swap},{depth},{nodes.length},{want.utf8ByteSize}"
