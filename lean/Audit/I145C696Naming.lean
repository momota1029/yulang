import Yulang.I145NumberedRowsC696

namespace Yulang.I145.C696.NamingAudit
open Yulang.I145.C696.Readback
open Core.PresenceGeneration (RowTerm)

theorem record_slot_order :
    traversalNames (cleanCode RecordGap.witnessCode) = [false,true] := by decide

theorem escaped_slot_order :
    traversalNames (cleanCode Escaping.witnessCode) = ([0,2,1] : List (Fin 3)) := by decide

theorem escaped_reuses_one_type_and_row_slot :
    number (cleanCode Escaping.witnessCode) (2 : Fin 3) = 1 := by decide

theorem repeated_atoms_are_ordered_once :
    normalizeNumberedRow (.join (.var 2) (.join (.var 0) (.var 2))) = .join (.var 0) (.var 2) := by
  have shown : sortedAtoms (.join (.var 2) (.join (.var 0) (.var 2))) = [0,2] := by cbv
  rw [normalizeNumberedRow,shown]
  rfl

#print axioms Yulang.I145.C696.Readback.code_eval_agrees
#print axioms Yulang.I145.C696.Readback.recover_number
#print axioms Yulang.I145.C696.Readback.numbered_eval
#print axioms Yulang.I145.C696.Readback.same_slot_number
#print axioms Yulang.I145.C696.Readback.normal_row_eval
#print axioms Yulang.I145.C696.Readback.orderedCode_eval
#print axioms record_slot_order
#print axioms escaped_slot_order
#print axioms escaped_reuses_one_type_and_row_slot
#print axioms repeated_atoms_are_ordered_once
end Yulang.I145.C696.NamingAudit
