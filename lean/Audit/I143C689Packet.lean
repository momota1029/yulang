import Yulang.I143IntervalPacket689
import Audit.I143C689PureArm

namespace Yulang.I143.C689.PacketAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (positive A B sites)
open IntervalPacket
open Common (Ty)
open Yulang.Inference (Base)

def i1 := IntervalAudit.input
def i2 : SymbolicEntry.Input 2 := ⟨positive.table,PendingInterval.author ⟨sites,.int⟩⟩
def both := [i1,i2]
def k1 := IntervalAudit.receipt
def k2 : PendingInterval.Interval 2 := ⟨⟨sites,.int⟩,A,i2.ast⟩
def rs := [k1,k2]
theorem from_two_actual_sources : read both = some rs := rfl

theorem actual_join_needed :
    bound rs 0 = .union (.base .bool) (.union (.base .int) .bottom) := rfl
theorem a_structural_model_exists : TypableAt (bound rs) both :=
  (read_models both rs from_two_actual_sources _).mp (least_valuation rs)

theorem no_basic_model (v : Fin 2 → Base) :
    ¬ TypableAt (FiniteGroundFamilies.value v) both := by
  intro yes
  have models := (read_models both rs from_two_actual_sources _).mpr yes
  have h1 := (BaseOrder.base_iff .bool (v A.center)).mp (models k1 List.mem_cons_self)
  have h2 := (BaseOrder.base_iff .int (v A.center)).mp (models k2 (List.mem_cons_of_mem _ List.mem_cons_self))
  have impossible := h1.trans h2.symm
  contradiction

def i2Separate : SymbolicEntry.Input 2 := ⟨[B,SymbolicAudit.C,B],i2.ast⟩
def two := [i1,i2Separate]
def twoReceipts : List (PendingInterval.Interval 2) := [k1,⟨k2.code,B,i2.ast⟩]
def concrete : Fin 2 → Base := fun k => if k = 0 then .bool else .int
theorem different_centers_can_remain_basic : TypableAt (FiniteGroundFamilies.value concrete) two := by
  apply (read_models two twoReceipts rfl _).mp
  intro a h
  rcases List.mem_cons.mp h with eq | rest
  · subst a
    exact Common.subtype_refl _
  · rcases List.mem_cons.mp rest with eq | no
    · subst a
      exact Common.subtype_refl _
    · cases no

end Yulang.I143.C689.PacketAudit

#print axioms Yulang.I143.C689.IntervalPacket.one_center
#print axioms Yulang.I143.C689.IntervalPacket.normal_models
#print axioms Yulang.I143.C689.IntervalPacket.least_valuation
#print axioms Yulang.I143.C689.IntervalPacket.read_exact
#print axioms Yulang.I143.C689.IntervalPacket.read_models
#print axioms Yulang.I143.C689.IntervalPacket.capture_feasibility
#print axioms Yulang.I143.C689.PacketAudit.a_structural_model_exists
#print axioms Yulang.I143.C689.PacketAudit.no_basic_model
#print axioms Yulang.I143.C689.PacketAudit.different_centers_can_remain_basic
