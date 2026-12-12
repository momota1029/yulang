import Goal.Main
open Yulang.Goal
#check (Impl.infer_sound : Sound Impl.infer)
#check (Impl.infer_principal_iff_complete : Principal Impl.infer ↔ Complete Impl.infer)
#print axioms Impl.infer_sound
#print axioms Impl.infer_principal_iff_complete
