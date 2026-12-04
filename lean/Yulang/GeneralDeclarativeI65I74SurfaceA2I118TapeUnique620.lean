import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Roster620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118

theorem site_determines_exactly_one_head_mark {f : File2} {g : Demand} {m n : SeatMark}
    (hm : AtSeat f g m) (hn : AtSeat f g n) (id : m.owner = n.owner) : m = n := by
  have h := scan_at_owner_iff_source_seat.mpr hm
  have h' := scan_at_owner_iff_source_seat.mpr hn
  rw [id] at h
  exact Option.some.inj (h.symm.trans h')

theorem original_tape_is_unique {f : File2} {g : Demand} {xs ys : List SeatMark}
    (hx : ExactTape f g xs) (hy : ExactTape f g ys) : xs = ys := by
  have nodup (l : List SeatMark) (h : ExactTape f g l) : l.Nodup :=
    h.1.imp (fun lt eq => Nat.ne_of_lt lt (congrArg SeatMark.owner eq))
  have hp : xs.Perm ys := (List.perm_ext_iff_of_nodup (nodup _ hx) (nodup _ hy)).mpr (fun m =>
    (hx.2 m).trans (hy.2 m).symm)
  apply List.Perm.eq_of_pairwise (le := fun a b : SeatMark => a.owner ≤ b.owner) _ 
    (hx.1.imp Nat.le_of_lt) (hy.1.imp Nat.le_of_lt) hp
  intro a b ha hb ab ba
  exact site_determines_exactly_one_head_mark ((hx.2 a).mp ha) ((hy.2 b).mp hb)
    (Nat.le_antisymm ab ba)

theorem changed_tape_cannot_certify_same_roster {f : File2} {g : Demand} {xs : List SeatMark}
    (hne : xs ≠ tape f g) : ¬ ExactTape f g xs :=
  fun h => hne (original_tape_is_unique h (ordered_original_tape_is_exact f g))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
