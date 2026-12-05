import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Origins652

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

private def require (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError label)

private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def occurrence (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(txt f).splitOn "\n\n" |>.length⟩

private def window (files : List OriginalFile) (s : FileSite) (t : String) : Bool :=
  files.any fun f => checkToken f s t

private def patch (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((txt f).replace a b).toUTF8}

private def dropEdge (c : Receipt) (b : Basis) : Receipt :=
  {c with edges := c.edges.filter (fun e => e.basis != b)}

private def flipEdge (c : Receipt) (b : Basis) : Receipt :=
  {c with edges := c.edges.map (fun e =>
    if e.basis == b then {e with low := e.high, high := e.low} else e)}

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let read (name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let entry ← read "entry" "entry.yu"
  let good ← read "rowgood" "rowgood.yu"
  let onlyMy ← read "rowgood-my" "rowgood.yu"
  let second ← read "rowsecond" "rowsecond.yu"
  let ep ← read "entry-pure" "entry.yu"
  let eb ← read "entry-both" "entry.yu"
  let er ← read "entry-both-reversed" "entry.yu"
  let fs := [entry,good]
  let q := occurrence entry
  let some p := readInput fs q | throw (IO.userError "original row argument")
  let [h] := p.loaded | throw (IO.userError "original row head")
  let a := p.argument
  let c := makeReceipt a h
  require "actual scoped body and declared return row" (a.nominal == "relay" &&
    a.declaredBinder == "e" && a.field == "run" && a.callback == "toss" &&
    a.body == .operation "flip" "coin" && a.body.lower == ["flip"])
  require "all argument sites exact in original UTF-8"
    (window fs a.callSite "my finalized = ({n: loop prepared}).view (packet)" &&
      window fs a.argumentSite "packet" && window fs a.declarationSite "'e" &&
      window fs a.fieldRowSite "'e" && a.declarationSite != a.fieldRowSite &&
      window fs a.constructorSite "relay" && window fs a.callbackSite "flip::coin()" &&
      a.operationDecl.any (fun (family,operation) =>
        window fs family "flip" && window fs operation "coin"))
  require "visible head is original child with exact independent binder and role"
    (p.visible == [h] && h.head.role == "Visit" && h.head.binder == "effect" &&
      window fs h.headerSite "our impl Visit ({n: 'a}) (relay 'effect):" &&
      window fs h.binderSite "'effect" && h.binderSite.path != a.argumentSite.path)
  require "row packet and source identities distinct from covariance"
    (c.kind == .row && c.polarity == .positive && c.edges.length == 6 &&
      c.edges[5]? == some ⟨.argument,.head,.covariance,a.argumentSite,h.binderSite⟩ &&
      Slot.argument.index != Slot.head.index && checkReceipt fs q c)
  let sameOpTextUnloaded := {good with path := "twin.yu"}
  require "unloaded identical candidate does not join the roster"
    (readInput (fs ++ [sameOpTextUnloaded]) q == some p)
  let privateFiles := [entry,onlyMy]
  let some pm := readInput privateFiles q | throw (IO.userError "private row argument")
  require "private child remains locally read but is absent from visible projection"
    (pm.argument == a && pm.loaded.length == 1 && pm.visible == [] &&
      pm.loaded[0]?.any (fun j => j.head.visibility == .privateChild) &&
      !(checkReceipt privateFiles q c))
  let some pp := readInput [ep,good] (occurrence ep) | throw (IO.userError "pure read")
  let some hp := pp.loaded.head? | throw (IO.userError "pure head")
  require "pure call instantiates empty lower requirement, same child head"
    (pp.argument.body == .pure && pp.argument.body.lower == [] &&
      pp.argument.operationDecl.isNone && hp == h &&
      checkReceipt [ep,good] (occurrence ep) (makeReceipt pp.argument hp))
  require "pure and operation packets cannot be exchanged"
    (!checkReceipt fs q (makeReceipt pp.argument hp) &&
      !checkReceipt [ep,good] (occurrence ep) c)
  let some ps := readInput [eb,good,second] (occurrence eb)
    | throw (IO.userError "two-head normal order")
  let some pr := readInput [er,good,second] (occurrence er)
    | throw (IO.userError "two-head reverse order")
  require "both visible heads recovered independent of supplied file order"
    (ps.visible.map (·.binderSite.path) == ["rowgood.yu","rowsecond.yu"] &&
      pr.visible == ps.visible.reverse &&
      readInput [eb,second,good] (occurrence eb) == some ps)
  for (label,bad) in [
      ("kind",{c with kind := .value}),
      ("polarity",{c with polarity := .negative}),
      ("missing covariant edge",dropEdge c .covariance),
      ("reversed inclusion",flipEdge c .covariance),
      ("borrowed path",{c with head := {h with binderSite := {h.binderSite with path := "twin.yu"}}}),
      ("wrong argument window",{c with argument := {a with argumentSite := a.fieldRowSite}}),
      ("edge origin",{c with edges := c.edges.map (fun e => {e with fromSite := a.fieldRowSite})}),
      ("physical endpoint",{c with edges := c.edges.map (fun e =>
        if e.basis == .covariance then {e with high := .argument} else e)})] do
    require ("reject forged " ++ label) (!checkReceipt (fs ++ [sameOpTextUnloaded]) q bad)
  for (label,bad) in [
      ("wrong operation",patch entry "flip::coin()" "flip::frog()"),
      ("field-local polymorphism",patch entry "['e] bool" "['local] bool"),
      ("literal effect annotation",patch entry "['e] bool" "[flip] bool"),
      ("wrong constructed nominal",patch entry "packet = relay" "packet = wheel"),
      ("non-argument terminal",patch entry ".view (packet)" ".view (true)"),
      ("no terminal call",patch entry "({n: loop prepared}).view (packet)" "true")] do
    require ("outside row reader: " ++ label) ((readInput [bad,good] q).isNone)
  let duplicate := patch entry "my toss ()" "act flip:\n    our retry: () -> bool\n\nmy toss ()"
  require "duplicate written act family is refused at the updated call ordinal"
    ((readInput [duplicate,good] (occurrence duplicate)).isNone)
  require "ordinal is genuinely tied to the call"
    ((readInput fs {q with row := q.row-1}).isNone &&
      (readInput fs {q with row := q.row+1}).isNone)
  require "unadapted old call does not cover new row positions"
    ((runPilot651 fs q).isNone)
  let some shadow := shapeProbe fs q | throw (IO.userError "shape-only probe")
  require "role application after shape projection retains actual selected child path"
    (match runPilot651 shadow.files shadow.occurrence with
    | some (.resolved (.role r _ t)) =>
      (match r.election with | some (.kept _) => true | _ => false) &&
        t.selected.any (fun x => x.path == h.headerSite.path)
    | _ => false)
  let some (.resolved (.role _ _ syntheticTrace)) := runShapeProbe fs q
    | throw (IO.userError "synthetic trace for reattachment")
  let some actualTrace := reattachRoleTrace fs shadow syntheticTrace
    | throw (IO.userError "role trace original reattachment")
  require "reattachment verifies actual child body across a changed header byte length"
    (actualTrace.seats[0]?.any (fun seat =>
      window fs seat.body "\"行・一\"" &&
      !syntheticTrace.seats[0]?.any (fun other => other.body == seat.body)) &&
      actualTrace.selected.any (fun site => window fs site (txt good |>.trimAsciiEnd |>.toString)))
  require "reattached call and both argument sites are actual byte windows"
    (actualTrace.call == a.callSite && actualTrace.arguments ==
      [⟨entry.path,q.row,1071,1089⟩,a.argumentSite] &&
      actualTrace.arguments[0]?.any (fun site => window fs site "{n: loop prepared}") &&
      window fs actualTrace.argumentRead "prepared")
  let tampered := {good with bytes := ((txt good).replace "行・一" "別・一").toUTF8}
  require "reattachment rejects stale original body, not merely same width"
    ((reattachRoleTrace [entry,tampered] shadow syntheticTrace).isNone)
  require "private head (shape-only control): no role election"
    (match runShapeProbe privateFiles q with
    | some (.resolved (.role r _ _)) => r.election.isNone
    | _ => false)
  require "both load orders (shape-only control): ambiguity"
    ([([eb,good,second],occurrence eb),([er,good,second],occurrence er)].all fun (ss,oq) =>
      match runShapeProbe ss oq with
      | some (.resolved (.role r _ _)) => r.election == some .ambiguous
      | _ => false)
  require "pure control (shape-only): produces same candidate and release"
    (runShapeProbe fs q == runShapeProbe [ep,good] (occurrence ep))
  let malformed := patch onlyMy "x.view y" "x.unrelated y"
  let badFiles := [entry,malformed]
  let some badProbe := shapeProbe badFiles q | throw (IO.userError "static probe scope")
  require "shape-only static scan checks loaded private child even when it cannot win"
    (match runShapeProbe badFiles q with
    | some (.staticRejected d) => !d.isEmpty
    | _ => false)
  let some (.staticRejected faults) := runShapeProbe badFiles q
    | throw (IO.userError "shadow static faults")
  let some actualFaults := faults.mapM (reattachStaticFault badFiles badProbe)
    | throw (IO.userError "reattach static method tokens")
  require "static remap authenticates original child header and mutated method windows"
    (actualFaults.any (fun d => d.kind == .unexpected && d.method.name == "unrelated" &&
      window badFiles d.implementation.site "Visit" &&
      window badFiles d.signature.site "view" && window badFiles d.method.site "unrelated") &&
      (faults.mapM (reattachStaticFault [entry,onlyMy] badProbe)).isNone)
  let k2 ← read "rowsecond-k2" "rowsecond.yu"
  require "both load orders (shape-only): K2 before visible ambiguity"
    ([([eb,good,k2],occurrence eb),([er,good,k2],occurrence er)].all fun (ss,oq) =>
      match runShapeProbe ss oq with
      | some (.resolved (.role r _ _)) => r.election == some .rejectedK2
      | _ => false)
