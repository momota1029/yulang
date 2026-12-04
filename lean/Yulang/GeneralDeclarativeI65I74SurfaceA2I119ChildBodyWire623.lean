import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyCounter623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119PostRead623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open SurfaceA1Goal570 (receiverType itemType)

/-- Physical byte positions are recomputed from the changed file. The
counterexample is not an attempt to replay the original C622 wire. -/
def exactCounterWire623 : Wire :=
  let i := exClaim.root
  let p := exClaim.producer
  let q := exClaim.consumer
  let addr := I118.address exFile.length i .parent
  let source := (⟨p,i⟩ : Issuer)
  ⟨roster exFile (.root "make_ready"),
    roster exFile (.child "LeftLabel" "seed"),
    roster exFile (.child "RightLabel" "seed"),
    roster exFile (.next "finish" "rose"),
    releasedPhysicalWrites623 exFile i pairImpl leftWhere rightWhere "out" (.outVar "x") 2 3 2,
    source,true,⟨source,addr,useSite exFile q finishCall "prepared",1⟩,
    none,2,⟨addr,receiverType q,.equal⟩,
    [(receiverType p,.singletonList 0),(itemType p,.nominal 0),(receiverType q,.nominal 2)],
    [(receiverType p,itemType p)],[]⟩

theorem counter_file_has_exact_declared_wire623 :
    ExactReleaseWire622 exFile exClaim exReference exactCounterWire623 := by
  exact ⟨roster_matches_authored_order623 _ _,
    roster_matches_authored_order623 _ _,roster_matches_authored_order623 _ _,
    roster_matches_authored_order623 _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exact_declared_wire_rejected623 :
    ∃ w, ExactReleaseWire622 exFile exClaim exReference w ∧
      checkOriginal positiveBytes 15 exClaim w = false :=
  ⟨exactCounterWire623,counter_file_has_exact_declared_wire623,all_wires_rejected _⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
