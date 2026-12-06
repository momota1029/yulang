import IncomingScope667

namespace Dots.I137.C667.Mask
open Dots.I137.C666

theorem agreement_recovery_window (path : String) (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation) (t : Three)
    (ok : Agreement path raw w opener mark zones s t) :
    ∃ selected : Nat, I137Observer662.RecoveryFree s.recovery ⟨w.lo,w.hi⟩ selected := by
  rcases ok with ⟨terminal,physical,observed,origin,equal⟩
  rcases origin with ⟨hp,hb,pre,body,shape,details⟩
  rcases details with ⟨root,rank,owner,selected,unique,order,cst,free⟩
  have windowExact :=
    (TerminalWindow.window_has_exact_raw_line raw pre.length (pre.length+body.length)).mpr
      ⟨pre,body,shape,rfl,rfl⟩
  have agree := Option.some.inj (terminal.symm.trans windowExact)
  have lo := congrArg Prod.fst agree
  have hi := congrArg Prod.snd agree
  change w.lo = pre.length at lo
  change w.hi = pre.length+body.length at hi
  refine ⟨rank,?_⟩
  rw [lo,hi]
  exact free

theorem known_interfering_recovery_blocks (path : String) (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation)
    (recs : List I137Observer662.Recovery) (result : I137Observer662.Recovery)
    (known : s.recovery = some recs) (mem : result ∈ recs)
    (touches : I137Observer662.PhysicalTouch ⟨w.lo,w.hi⟩ result.extent) :
    checkAgreement path raw w opener mark zones s = none := by
  cases h : checkAgreement path raw w opener mark zones s with
  | none => rfl
  | some t =>
    have a := (check_agreement_exact _ _ _ _ _ _ _ _).mp h
    obtain ⟨selected,rr,matching,clean⟩ := agreement_recovery_window _ _ _ _ _ _ _ _ a
    have eq : recs = rr := Option.some.inj (known.symm.trans matching)
    subst rr
    exact False.elim (clean result mem (Or.inr touches))

theorem zero_recovery_in_inclusive_terminal_window_blocks (path : String) (raw : List UInt8)
    (w : Range) (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation)
    (recs : List I137Observer662.Recovery) (p : Nat) (owner : Option Nat)
    (observed : s.recovery = some recs)
    (mem : ⟨owner,⟨p,p⟩⟩ ∈ recs) (within : w.lo ≤ p ∧ p ≤ w.hi) :
    scopedAgreement path raw w opener mark zones s = none := by
  have block := known_interfering_recovery_blocks path raw w opener mark zones s recs
    ⟨owner,⟨p,p⟩⟩ observed mem (Or.inl ⟨rfl,within.1,within.2⟩)
  simp [scopedAgreement,block]

/-- Abstract theorem for the reported historical reserved-argument test;
does not freshly obtain those markers from a Rust run. -/
theorem both_reported_reserved_anchors_can_block (path : String) (raw : List UInt8)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation)
    (recs : List I137Observer662.Recovery) (a b : Option Nat)
    (observed : s.recovery = some recs)
    (either : ⟨a,⟨1192,1192⟩⟩ ∈ recs ∨ ⟨b,⟨1196,1196⟩⟩ ∈ recs) :
    scopedAgreement path raw ⟨1145,1197⟩ opener mark zones s = none := by
  rcases either with h|h
  · exact zero_recovery_in_inclusive_terminal_window_blocks _ _ _ _ _ _ _ _ 1192 a observed h (by decide)
  · exact zero_recovery_in_inclusive_terminal_window_blocks _ _ _ _ _ _ _ _ 1196 b observed h (by decide)

#print axioms agreement_recovery_window
#print axioms known_interfering_recovery_blocks
#print axioms zero_recovery_in_inclusive_terminal_window_blocks
#print axioms both_reported_reserved_anchors_can_block

end Dots.I137.C667.Mask
