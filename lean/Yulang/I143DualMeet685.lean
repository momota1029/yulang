import Yulang.I143TermBoundary685

namespace Yulang.I143.C685.DualMeet
open ArrowShape (E O atStep probe_eq)
open Common (Ty Row rowLe rowEmpty arrow Subtype)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags tagAt tagAt_eq next next_fresh)
open Yulang.I143.C684

def put (i : Fin n) (ls : Fin n → Ty) (t : Ty) : Fin n → Ty :=
  fun j => if j = i then t else ls j
@[simp] theorem at_self (i : Fin n) (ls : Fin n → Ty) (t : Ty) : put i ls t i = t := by
  simp [put]
theorem at_other (i j : Fin n) (other : j ≠ i) (ls : Fin n → Ty) (t : Ty) :
    put i ls t j = ls j := by simp [put,other]

def family (i : Fin n) (p : UpperContext.Upper (Fin n)) (ri ro : Row) (ls : Fin n → Ty) : Ty :=
  .inter (ls i) (arrow (ls i) ri (p.value ls) ro)

def familyFlip (i : Fin n) (p : UpperContext.Upper (Fin n)) (ri ro : Row) (ls : Fin n → Ty) : Ty :=
  .inter (arrow (ls i) ri (p.value ls) ro) (ls i)

def constantLower {ι : Type} (B : Ty) : Directional.Lower ι :=
  Directional.Lower.achieved (fun _ => B) B (fun _ => .top) (fun _ => Common.subtype_refl _) (Common.subtype_refl _)

def argUpper (i : Fin n) (p : UpperContext.Upper (Fin n))
    (stable : ∀ ls t, p.value (put i ls t) = p.value ls) (ri ro : Row) :
    UpperContext.Upper (Fin n) where
  value := family i p ri ro
  bound := arrow .bottom ri p.bound ro
  bracket ls := Common.subtype_trans
    (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2)
    (C679.ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.bottom_subtype _) (p.bracket ls))
  transfer := by
    intro d r Q all
    let x : Fin n → Ty := fun _ => .top
    have topCase (ls : Fin n → Ty) :
        ProducerLeAt rowLe r (Common.observeTy d (arrow .top ri (p.value ls) ro)) Q := by
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro e o h
      have witnessed := (producerLeAt_iff_probe _ _ _).mp (all (put i ls .top)) e o h
      change ProbeAt rowLe r e (.inter (Common.observeTy d (put i ls .top i))
        (Common.observeTy d (arrow (put i ls .top i) ri (p.value (put i ls .top)) ro))) o at witnessed
      rw [at_self,stable,CommonFinite.probeAt_inter] at witnessed
      rcases witnessed with bad | yes
      · rw [probe_eq] at bad
        cases o <;> first | exact CommonFinite.probeAt_trivial _ _ | contradiction
      · exact yes
    have topBound := (Directional.arrowUpper (constantLower .top) p ri ro).transfer d r Q topCase
    change ProducerLeAt rowLe r (Common.observeTy d (arrow .top ri p.bound ro)) Q at topBound
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases d with
    | zero => exact (producerLeAt_iff_probe _ _ _).mp topBound e o h
    | succ d =>
      cases o with
      | arrowArgument k =>
        cases r with
        | zero => trivial
        | succ r =>
          let j := next (tags (e.types k))
          let tag := C679.NoFiniteProbes.tagged j
          have tested := (producerLeAt_iff_probe _ _ _).mp (all (put i x tag)) e (.arrowArgument k) h
          change ProbeAt rowLe (r+1) e
            (.inter (Common.observeTy (d+1) (put i x tag i))
            (Common.observeTy (d+1) (arrow (put i x tag i) ri _ ro))) (.arrowArgument k) at tested
          rw [at_self,CommonFinite.probeAt_inter] at tested
          obtain dead | le := tested
          · change ProbeAt rowLe (r+1) e (tagAt (d+1) j) (.arrowArgument k) at dead
            rw [tagAt_eq] at dead
            contradiction
          · change atStep (r+1) (e.types k) (tagAt d j) at le
            have mark : ProbeAt rowLe r e (tagAt d j) (.variant j .trivial) := by
              rw [tagAt_eq,probe_eq]
              exact ⟨rfl,by cases d <;> trivial⟩
            have bottom := FreshArrow.forces (e.types k) j r e (next_fresh _) (le e _ mark)
            exact (producerLeAt_iff_probe _ _ _).mp bottom
      | _ =>
        all_goals
          have mv := (producerLeAt_iff_probe _ _ _).mp topBound e _ h
          cases r <;> exact mv

def flip (i : Fin n) (p : UpperContext.Upper (Fin n))
    (stable : ∀ ls t, p.value (put i ls t) = p.value ls) (ri ro : Row) :
    UpperContext.Upper (Fin n) where
  value := familyFlip i p ri ro
  bound := arrow .bottom ri p.bound ro
  bracket ls := Common.subtype_trans
    (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1)
    (C679.ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.bottom_subtype _) (p.bracket ls))
  transfer := by
    intro d r Q all
    apply (argUpper i p stable ri ro).transfer d r Q
    intro ls
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    have used := (producerLeAt_iff_probe _ _ _).mp (all ls) e o h
    exact (CommonFinite.probeAt_inter _ _ _ _).mpr
      (Or.comm.mp ((CommonFinite.probeAt_inter _ _ _ _).mp used))

end Yulang.I143.C685.DualMeet
