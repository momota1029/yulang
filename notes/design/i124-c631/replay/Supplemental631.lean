import Yulang.GeneralDeclarativeI65I74SurfaceA2I124LegacyControls631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Supplemental

def accept (n : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError ("FAIL " ++ n))
  IO.println ("PASS " ++ n)

def load (n : String) : IO ByteArray := IO.FS.readBinFile ("../fixtures/" ++ n ++ ".yu")

def run : IO Unit := do
  let lb ← load "label-default"
  let kb ← load "keep-explicit"
  let db ← load "keep-default"
  let some lf := decode lb | throw (IO.userError "label bytes")
  let some kf := decode kb | throw (IO.userError "keep bytes")
  let some df := decode db | throw (IO.userError "default keep bytes")
  let some (lc,lw) := replay631Compat lf lf.consumerRow | throw (IO.userError "label replay")
  let some (kc,kw) := replay631Compat kf kf.consumerRow | throw (IO.userError "keep replay")
  let some (dc,dw) := replay631Compat df df.consumerRow | throw (IO.userError "default keep replay")
  let [one] := lw.returns | throw (IO.userError "one real return expected")
  let [hit] := lw.inspections | throw (IO.userError "one hit expected")
  let root :: _ := hit.points | throw (IO.userError "root point expected")
  accept "C627 genuine edge but wrong written root point"
    (!check631Compat lb lf.consumerRow lc {lw with returns := [{one with point := root}]})
  accept "C627 substituted grant address and removed fresh graph"
    (!check631Compat lb lf.consumerRow lc {lw with argumentRead :=
      {lw.argumentRead with grant := {lw.argumentRead.grant with address := 0}}} &&
     !check631Compat lb lf.consumerRow lc {lw with freshGraph := {lw.freshGraph with edges := []}})
  accept "C627 forged edge target is the non-aliased raw RHS"
    (!check631Compat lb lf.consumerRow lc {lw with returns :=
      [{one with path := one.path.map fun edge => {edge with target := lw.freshGraph.rhs}}]})
  let some label := String.fromUTF8? lb | throw (IO.userError "label UTF-8")
  let renamed := (label.replace "loop" "recur" |>.replace "next:" "tail:").toUTF8
  let some rf := decode renamed | throw (IO.userError "renamed recursion decoder")
  let some (rc,rw) := replay631Compat rf rf.consumerRow | throw (IO.userError "renamed recursion replay")
  accept "C627 renamed actual recursion and field, old certificate invalid"
    (check631Compat renamed rf.consumerRow rc rw && rw.freshGraph.field != lw.freshGraph.field &&
      rw.returns.length == 1 && !check631Compat renamed lf.consumerRow lc lw)
  accept "C628 default versus explicit leaves do not change ordinary elections"
    ((kw.release.base.left,kw.release.base.right,kw.release.base.root) ==
       (dw.release.base.left,dw.release.base.right,dw.release.base.root) &&
      dc.outcome == kc.outcome)
  accept "C628 forged default type over explicit and wrong projection write origins"
    (!check631Compat kb kf.consumerRow kc {kw with release :=
      {kw.release with left := {kw.release.left with ty := dw.release.left.ty}}} &&
     !check631Compat kb kf.consumerRow kc {kw with release :=
      {kw.release with extraWrites := kw.release.extraWrites.map fun z => {z with site := ⟨0,1⟩}}} &&
     !check631Compat kb kf.consumerRow kc {kw with release :=
      {kw.release with extraWrites := kw.release.extraWrites.map fun z => {z with address := z.address+1}}})
  let rival : Impl629 := ⟨"LeftLabel",.named "seed",[],
    [("out",.ordinary (.named "azure"))],some ("left_label",.string "rival")⟩
  let two := ({kf with decls := kf.decls ++ [.impl rival]} : Source).emit.toUTF8
  let some tf := decode two | throw (IO.userError "same-head competing outcome")
  accept "C628 two same ordinary heads with distinct named outputs remain ambiguous"
    (((tape tf (.child "LeftLabel" "seed")).filter Seat.hit).length == 2 &&
      (replay631Compat tf tf.consumerRow).isNone)
  let some keep := String.fromUTF8? kb | throw (IO.userError "keep UTF-8")
  let differentDefault := (keep.replace
    "type out = rose\n    our x.left_label: () -> str"
    "type out = azure\n    our x.left_label: () -> str").toUTF8
  let some df := decode differentDefault | throw (IO.userError "distinct overwritten default")
  let some (ec,ew) := replay631Compat df df.consumerRow | throw (IO.userError "explicit should override distinct default")
  accept "explicit rose beats a different written default azure on the actually projected leaf"
    (check631Compat differentDefault df.consumerRow ec ew && ew.release.left.ty.nominal == "rose" &&
      !ew.release.left.ty.origin.isDefault && ec.outcome == kc.outcome)
  accept "exact raw directed and ordinary-equality constraints survive projected release"
    (kw.freshGraph.rawIntervals == [(53,52),(52,63),(63,52)] &&
      kw.argumentRead.before.isNone && kw.argumentRead.equality.kind == .equal)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Supplemental

def main := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Supplemental.run
