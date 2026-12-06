import Geometry662
import Yulang.I137C663Gap
import Yulang.I137C663Prefix

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Observer662 I137Header662 I137Prefix663

/-- Re-check the exact acquired prefix inside the entry. No pre-read
scope flag, no caller-provided tape, and nothing about success of
method selection is needed. Compare remains a separate observation. -/
def guardedPrediction663 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option Expected662 := do
  let p ← lexicalPack files q
  let (pre,_) ← sourceSlices files p.call
  if incomingRootScoped pre.toList then predict662 files q else none

def GuardedPrefix663 (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p pre line,
    LexicalPackWritten files q p ∧ SlicesWritten files p.call pre line ∧
    pre.toList.getLast? = some '\n' ∧ ReadsScoped I137Prefix661.initial pre.toList I137Prefix661.initial

theorem guarded_prediction_exact663 (files : List OriginalFile) (q : OriginalOccurrence)
    (o : Expected662) :
    guardedPrediction663 files q = some o ↔
      GuardedPrefix663 files q ∧ predict662 files q = some o := by
  constructor
  · intro h
    unfold guardedPrediction663 at h
    obtain ⟨p,pack,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨pre,line⟩,sl,h⟩ := Option.bind_eq_some_iff.mp h
    change (if incomingRootScoped pre.toList then predict662 files q else none) = some o at h
    split at h
    next a =>
      exact ⟨⟨p,pre,line,(lexical_pack_exact _ _ _).mp pack,(slices_exact _ _ _ _).mp sl,
        (incoming_scoped_exact _).mp a⟩,h⟩
    next => contradiction
  · rintro ⟨⟨p,pre,line,pack,sl,root⟩,h⟩
    simp [guardedPrediction663,(lexical_pack_exact _ _ _).mpr pack,(slices_exact _ _ _ _).mpr sl,
      (incoming_scoped_exact _).mpr root,h]

/-- The physical gap already retained by C662 is exactly the horizontal
run required by the local LParen/ML dispatch. This does not assume the
reported gap byte count, ask a pretty-printer, or consult a CST. -/
theorem original_separator_ml663 {line n m : String} {r a : List Token} {p : OwnedTape}
    (h : OnePhysicalCall line n m r a p) (base : Nat) :
    ∃ gap tail,
      (rawOf p.separator).toList = gap ∧ (rawOf p.argument).toList = '('::tail ∧ gap ≠ [] ∧
      I137Gap663.parenChoice false base .all
        (I137Gap663.horizontalParts
          (I137Gap663.splitHorizontal ((rawOf p.separator).toList ++
            (rawOf p.argument).toList)).1) = .mlArgument := by
  obtain ⟨_,_,_,sep,arg,all,_⟩ := h
  cases se : p.separator with
  | nil => simp [se] at sep
  | cons g gs =>
    cases gs with
    | cons v vs => simp [se] at sep
    | nil =>
      have tag : g.token = .gap := by simpa [se,tokenOf] using sep
      have gsp : Spelled g := all g (by simp [OwnedTape.pieces,se])
      have gp : g.chars ≠ [] ∧ g.chars.all I137Gap663.horizontal = true := by
        simpa [Spelled,tag,horizontal,I137Gap663.horizontal] using gsp
      cases ae : p.argument with
      | nil => simp [ae,argCore] at arg
      | cons start rest =>
        have first : start.token = .p '(' := by
          have e := congrArg List.head? arg
          simpa [ae,argCore,tokenOf] using e
        have asp : Spelled start := all start (by simp [OwnedTape.pieces,ae])
        have sp : start.chars = ['('] := by simpa [Spelled,first] using asp
        refine ⟨g.chars,rest.flatMap (·.chars),?_,?_,gp.1,?_⟩
        · simp [rawOf]
        · simp [rawOf,sp]
        · simpa [rawOf,se,ae,sp,gp.1] using I137Gap663.raw_tail_paren g.chars
            (rest.flatMap (·.chars)) base gp.2

theorem guarded_original_and_local_gap663 (files : List OriginalFile) (q : OriginalOccurrence)
    (o : Expected662) (ok : guardedPrediction663 files q = some o) (base : Nat) :
    GuardedPrefix663 files q ∧ Predicted662 files q o ∧
    FitsTerminal662 (span662 o.original) o.spans ∧
    ∃ tape n m r a line gap tail,
      OnePhysicalCall line n m r a tape ∧ (rawOf tape.separator).toList = gap ∧
      (rawOf tape.argument).toList = '('::tail ∧ gap ≠ [] ∧
      I137Gap663.parenChoice false base .all
        (I137Gap663.horizontalParts (I137Gap663.splitHorizontal (gap ++ '('::tail)).1)
        = .mlArgument := by
  obtain ⟨pre,prior⟩ := (guarded_prediction_exact663 _ _ _).mp ok
  have pred := predict_has_original_windows prior
  refine ⟨pre,pred,prediction_fits_terminal662 _ _ _ prior,?_⟩
  obtain ⟨_,tape,_,line,n,m,r,a,_,_,_,_,_,call,_⟩ := pred
  obtain ⟨gap,tail,g1,g2,g3,d⟩ := original_separator_ml663 call base
  exact ⟨tape,n,m,r,a,line,gap,tail,call,g1,g2,g3,by simpa only [← g1,← g2] using d⟩

/-- Conditional on the supplied retained snapshot, the bridge says
nothing about old def-use lowering or success of the call. A production
adapter must still acquire this observation from the actual parser. -/
def compareGuarded663 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) : Bool :=
  (guardedPrediction663 files q).any fun o =>
    I137Observer662.compare (span662 o.original) bs rs o.spans

theorem compare_guarded_exact663 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    compareGuarded663 files q bs rs = true ↔
      GuardedPrefix663 files q ∧ ∃ o,
        predict662 files q = some o ∧ SameOwner (span662 o.original) bs rs o.spans := by
  unfold compareGuarded663
  cases eq : guardedPrediction663 files q with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    rintro ⟨p,o,predict,owner⟩
    rw [((guarded_prediction_exact663 _ _ _).mpr ⟨p,predict⟩)] at eq
    contradiction
  | some o =>
    obtain ⟨p,predict⟩ := (guarded_prediction_exact663 _ _ _).mp eq
    simp [compare_exact,p,predict]

#print axioms guarded_prediction_exact663
#print axioms original_separator_ml663
#print axioms guarded_original_and_local_gap663
#print axioms compare_guarded_exact663

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
