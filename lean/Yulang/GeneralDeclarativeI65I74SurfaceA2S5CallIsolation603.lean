import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Compose603

/-! Equal root rosters within one file do not identify call
occurrences. In particular, later physical observations cannot reuse a
receipt merely because the ordinary method and candidate list agree. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S1 S1.File596

theorem written_seat_only_depends_on_the_call_method
    {f : File} {c d : Call} (method : c.method = d.method) (s : Seat) :
    WrittenListSeat f c s ↔ WrittenListSeat f d s := by
  simp only [WrittenListSeat,method]

theorem original_known_list_calls_with_same_method_share_all_ordered_seats
    {b : ByteArray} {f : File} {q q' : Nat} {c d : Call}
    (auth : AuthoredFile b f) (here : CallAt f q c) (there : CallAt f q' d)
    (method : c.method = d.method) :
    (rosterOriginal b q).map Prod.snd = (rosterOriginal b q').map Prod.snd := by
  obtain ⟨p,ss,ran,one⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth here
  obtain ⟨p',ss',ran',two⟩ := unchanged_scoped_s5_original_list_roster_holds b f q' d auth there
  have seats : ss = ss' :=
    sorted_physical_rosters_with_the_same_seats_are_equal one.physicalOrder two.physicalOrder
      (fun s => (one.membership s).trans
        ((written_seat_only_depends_on_the_call_method method s).trans (two.membership s).symm))
  simp [ran,ran',seats]

theorem computed_preparations_at_distinct_written_calls_are_distinct
    {b : ByteArray} {f : File} {q q' : Nat} {c d : Call}
    {p p' : S4.Prepared} {ss ss' : List Seat}
    (auth : AuthoredFile b f) (here : CallAt f q c) (there : CallAt f q' d)
    (distinct : q ≠ q')
    (run : rosterOriginal b q = some (p,ss)) (run' : rosterOriginal b q' = some (p',ss')) :
    p ≠ p' := by
  obtain ⟨x,rs,computed,one⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth here
  obtain ⟨y,ts,computed',two⟩ := unchanged_scoped_s5_original_list_roster_holds b f q' d auth there
  have hx : x = p := congrArg Prod.fst (Option.some.inj (computed.symm.trans run))
  have hy : y = p' := congrArg Prod.fst (Option.some.inj (computed'.symm.trans run'))
  subst x
  subst y
  intro eq
  have owner1 : p.scheme.originalPrefix.callOwner = q := one.prepared.scheme.prefixExact.1
  have owner2 : p'.scheme.originalPrefix.callOwner = q' := two.prepared.scheme.prefixExact.1
  exact distinct (owner1.symm.trans (eq ▸ owner2))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
