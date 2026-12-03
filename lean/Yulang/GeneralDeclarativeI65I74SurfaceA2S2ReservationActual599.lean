import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Reservations599
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Actual599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ReservationActual599

open S1 S2 S2.Actual599

def twinLeftWhere : Reservation := twinObserved.reservations[2]'(by decide)
def twinRightWhere : Reservation := twinObserved.reservations[4]'(by decide)

theorem duplicate_authored_where_rhs_keep_two_different_exact_source_receipts :
    checkPrefix twinText.toByteArray 12 twinObserved = true ∧
    readReservation twinObserved 7 .whereResult = some twinLeftWhere ∧
    readReservation twinObserved 8 .whereResult = some twinRightWhere ∧
    rawSpelling twinLeftWhere.mark = " 'r" ∧ rawSpelling twinRightWhere.mark = " 'r" ∧
    twinLeftWhere.raw = ⟨314,317⟩ ∧ twinRightWhere.raw = ⟨413,416⟩ ∧
    twinLeftWhere.id = 67 ∧ twinRightWhere.id = 69 ∧
    readReservation twinObserved 6 .whereResult = none := by
  exact ⟨actual_duplicate_parent_call_has_raw_prefix_but_no_unique_head_trace.1,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_output_free_prefix_has_no_source_reservation_at_any_key (i : Nat) (k : OutputKind) :
    readReservation plainObserved i k = none := rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ReservationActual599
