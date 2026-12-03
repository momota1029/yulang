import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Order602

/-! A file-first roster-only checker, not a Packet/report entry point.
No caller-supplied prepared value, claimed model or criterion of success. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5

def checkOriginalRoster (b : ByteArray) (q : Nat) (claimed : List Seat) : Bool :=
  match rosterOriginal b q with
  | none => false
  | some (_,actual) => claimed == actual

theorem roster_file_checker_requires_the_exact_ordered_computation
    {b : ByteArray} {q : Nat} {claimed : List Seat} :
    checkOriginalRoster b q claimed = true ↔
      ∃ p, rosterOriginal b q = some (p,claimed) := by
  unfold checkOriginalRoster
  cases run : rosterOriginal b q with
  | none => simp
  | some result =>
    obtain ⟨p,seats⟩ := result
    constructor
    · intro good
      simp only [beq_iff_eq] at good
      exact ⟨p,by rw [good]⟩
    · rintro ⟨t,h⟩
      have eq : seats = claimed := congrArg Prod.snd (Option.some.inj h)
      simpa only [beq_iff_eq] using eq.symm

theorem roster_file_checker_rejects_any_different_claim
    {b : ByteArray} {q : Nat} {p : S4.Prepared}
    {seats claimed : List Seat}
    (run : rosterOriginal b q = some (p,seats))
    (different : claimed ≠ seats) : checkOriginalRoster b q claimed = false := by
  simp [checkOriginalRoster,run,different]

/-- Conditional on the frozen claim, exact membership plus authored rank
certifies the narrow roster checker. This applies the goal, not proves it. -/
theorem checked_roster_iff_direct_membership_and_order_under_frozen_goal
    (fixed : ScopedS5OriginalListRoster602)
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : S1.File596.AuthoredFile b f) (call : CallAt f q c) (claim : List Seat) :
    checkOriginalRoster b q claim = true ↔
      (∀ s, s ∈ claim ↔ WrittenListSeat f c s) ∧
      claim.Pairwise (fun a b => a.ordinal < b.ordinal) := by
  obtain ⟨p,actual,run,exactRoster⟩ := fixed b f q c auth call
  constructor
  · intro checked
    rw [roster_file_checker_requires_the_exact_ordered_computation] at checked
    obtain ⟨pp,other⟩ := checked
    have same : actual = claim := congrArg Prod.snd (Option.some.inj (run.symm.trans other))
    exact same ▸ ⟨exactRoster.membership,exactRoster.physicalOrder⟩
  · rintro ⟨mem,ordered⟩
    have same := sorted_physical_rosters_with_the_same_seats_are_equal exactRoster.physicalOrder
      ordered (fun s => (exactRoster.membership s).trans (mem s).symm)
    exact roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,same ▸ run⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
