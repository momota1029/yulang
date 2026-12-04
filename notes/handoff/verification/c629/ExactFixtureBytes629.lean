import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Fixtures629

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Fixtures

def main : IO Unit := do
  for (n,t) in [("label-default",labelDefault),("keep-explicit",keepExplicit),
      ("undeclared-member",undeclaredMember),("wrong-explicit-body",wrongExplicitBody),
      ("wrong-impl-type",wrongImplType)] do
    let b ← IO.FS.readBinFile ("../fixtures/" ++ n ++ ".yu")
    if b != t.toUTF8 then throw (IO.userError ("file bytes differ: " ++ n))
    IO.println ("PASS exact Lean witness bytes: " ++ n ++ " (" ++ toString b.size ++ ")")
