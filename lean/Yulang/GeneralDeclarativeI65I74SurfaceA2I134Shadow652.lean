import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Graph652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

/-! Shape-only experimental adapter. Do not interpret the resulting legacy
report or synthetic atom as proof of original row semantics or source
origins. This follows the data flow needed for the later product theorem. -/

def probeMarker := "rowcarrierprojection"
def probeTag := "token"

structure ShadowBlock where
  actual : Block
  text : String
  copied : Bool
  deriving DecidableEq, Repr

private def copy (b : Block) : ShadowBlock := ⟨b,b.text,true⟩

def emitShadow (path : String) (bs : List ShadowBlock) : OriginalFile :=
  ⟨path,(String.intercalate "\n\n" (bs.map ShadowBlock.text) ++ "\n").toUTF8⟩

structure SameShapeProbe where
  files : List OriginalFile
  occurrence : OriginalOccurrence
  input : InputRead
  blockMap : List (String × List ShadowBlock)

private def entryShadowBlock (r : ReadEntry) (a : ArgumentRead) (b : Block) : Option ShadowBlock :=
  if b.origin.row = a.declarationSite.row then
    some ⟨b,"enum " ++ probeMarker ++ " = " ++ probeTag,false⟩
  else if b.origin.row = a.callbackSite.row || b.origin.row = a.constructorSite.row ||
      (readAct b.text).isSome then none
  else if b.origin.row + 1 = a.callSite.row then do
    let (release,_) ← split2 b.text "\n"
    let cc := a.call.prefix ++ probeMarker ++ "::" ++ probeTag ++ ")"
    if checkToken r.file a.callSite a.call.text then
      some ⟨b,release ++ "\n" ++ cc,false⟩
    else none
  else some (copy b)

private def childShadowBlock (f : OriginalFile) (a : ArgumentRead) (b : Block) : ShadowBlock :=
  match readHead f b with
  | some h =>
    if h.head.nominal == a.nominal then
      let tail := (splitAll b.text "\n").drop 1
      let header := h.head.visibility.text ++ "impl " ++ h.head.role ++ " " ++ h.head.first.emit ++
        " " ++ probeMarker ++ ":"
      ⟨b,String.intercalate "\n" (header :: tail),false⟩
    else copy b
  | none => copy b

/-- Deliberately conservative new-text collision check. The synthetic
identifier must not appear in any original loaded block. Unloaded bytes
are not scanned, and original file layout failures are not repaired. -/
def shapeProbe (files : List OriginalFile) (q : OriginalOccurrence) : Option SameShapeProbe := do
  let r ← readEntry files q.path
  let a ← readArgument r q
  let blocks := r.core ++ r.directives ++ r.children.flatMap (·.blocks)
  if blocks.any (fun b => (b.text.splitOn probeMarker).length != 1) then none else
    let es := r.directives.map copy ++ r.core.filterMap (entryShadowBlock r a)
    let cs := r.children.map (fun c => (c.file.path,c.blocks.map (childShadowBlock c.file a)))
    let named := (r.file.path,es) :: cs
    let projected := named.map fun (path,bs) => emitShadow path bs
    let retained := files.filter fun f => !(named.any (fun (p,_) => p == f.path))
    return ⟨projected ++ retained,⟨r.file.path,es.length⟩,⟨a,readLoadedHeads r a⟩,named⟩

open I133 I133.I136 in
def runShapeProbe (files : List OriginalFile) (q : OriginalOccurrence) :
    Option Pilot650 := do
  let p ← shapeProbe files q
  runPilot651 p.files p.occurrence

theorem shadow_copied_literal (b : Block) : (copy b).text = b.text ∧ (copy b).actual = b :=
  ⟨rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
