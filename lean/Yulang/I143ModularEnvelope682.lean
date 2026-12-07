import Yulang.I143FlatDefault682

/-! Keep the calculus of polar envelopes separate from recognition.
A constructor may use alternate finite views, provided the stored
brackets and both adaptive transfers are proved. -/
namespace Yulang.I143.C682.ModularEnvelope

open Common (Ty Row rowLe Subtype arrow)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T branches)
open C681.RankPackets (outputs branchUnion)
open C681.ArgumentProjection (branchMeet observeArrow)
open C681.AdaptiveTags (tags next next_fresh)
open C681.StableTagSupport (branch_support meet_support)
open C681.UnboundedBundles (output_support union_support)
open C679.NoFiniteProbes (tagged)

structure Envelope (ι : Type) where
  value : (ι → Ty) → Ty
  lower : Ty
  upper : Ty
  brackets : ∀ e, Subtype lower (value e) ∧ Subtype (value e) upper
  transfer : ∀ d r (Q : T) i, i ∉ tags Q →
    (ProducerLeAt rowLe r Q (Common.observeTy d (value (fun _ => tagged i))) →
      ProducerLeAt rowLe r Q (Common.observeTy d lower)) ∧
    (ProducerLeAt rowLe r (Common.observeTy d (value (fun _ => tagged i))) Q →
      ProducerLeAt rowLe r (Common.observeTy d upper) Q)

variable {ι : Type}

def template (s : NestedEnvelope.Template ι) : Envelope ι where
  value e := NestedEnvelope.eval e s
  lower := NestedEnvelope.extreme false s
  upper := NestedEnvelope.extreme true s
  brackets := NestedEnvelope.brackets s
  transfer := NestedEnvelope.finite s

def Envelope.fn (a b : Envelope ι) (ri ro : Row) : Envelope ι where
  value e := arrow (a.value e) ri (b.value e) ro
  lower := arrow a.upper ri b.lower ro
  upper := arrow a.lower ri b.upper ro
  brackets e := ⟨C679.ArrowJoin.arrow_mono _ _ (a.brackets e).2 (b.brackets e).1,
    C679.ArrowJoin.arrow_mono _ _ (a.brackets e).1 (b.brackets e).2⟩
  transfer := by
    intro depth rank Q i fresh
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [observeArrow]
      have fR : i ∉ tags (C681.ResultView.view Q) := fun m => fresh (NestedEnvelope.view_tags Q m)
      have fH (xs : List T) (m : xs ∈ outputs Q) : i ∉ tags (branchUnion xs) :=
        fun x => fresh (union_support xs _ (fun t mt => output_support Q xs m t mt) x)
      have fL (xs : List T) (m : xs ∈ branches Q) : i ∉ tags (branchMeet xs) :=
        fun x => fresh (meet_support xs _ (fun t mt => branch_support Q xs m t mt) x)
      cases rank with
      | zero =>
        constructor
        · intro h
          obtain ⟨fixed,bound⟩ := (NestedEnvelope.target_zero _ _ _ _ _).mp h
          exact (NestedEnvelope.target_zero _ _ _ _ _).mpr ⟨fixed,(b.transfer d 0 _ i fR).1 bound⟩
        · intro h
          obtain ⟨fixed,bound⟩ := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp h
          exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr ⟨fixed,
            fun xs m => (b.transfer d 0 _ i (fH xs m)).2 (bound xs m)⟩
      | succ r =>
        constructor
        · intro h
          obtain ⟨fixed,⟨xs,m,uses⟩,bound⟩ := (C681.ResultView.target_full _ _ _ _ _ _).mp h
          exact (C681.ResultView.target_full _ _ _ _ _ _).mpr ⟨fixed,
            ⟨xs,m,fun t mt => (a.transfer d r t i (fun z => fresh (branch_support Q xs m t mt z))).2 (uses t mt)⟩,
            (b.transfer d (r+1) _ i fR).1 bound⟩
        · intro h
          obtain ⟨fixed,left,right⟩ := (C681.RankPackets.source_arrow r _ _ _ _ _).mp h
          exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr ⟨fixed,
            fun xs m => (a.transfer d r _ i (fL xs m)).1 (left xs m),
            fun xs m => (b.transfer d (r+1) _ i (fH xs m)).2 (right xs m)⟩

private def table (l : Nat) (u : T) (j : Nat) : T :=
  if j = l then .top else u

private theorem flat_comparison (l k d : Nat) (different : l ≠ k) (x : Ty) :
    Common.observeTy (d+1) (FlatDefault.comparison l k x) =
      FlatRecord.flat (table l (Common.observeTy d x)) [l,k] := by
  simp only [FlatDefault.comparison,Common.required,FlatRecord.flat,table,
    ite_eq_right (Ne.symm different)]
  rfl

private theorem default_mono (l k : Nat) (different : l ≠ k) {x y a b : Ty} (le : Subtype x y) :
    Subtype (FlatDefault.original l k x a) (FlatDefault.original l k y b) :=
  Common.subtype_trans (FlatDefault.concrete_width l k different x a).1
    (Common.subtype_trans
      (Common.common_record_mono l (Common.subtype_refl _)
        (Common.common_record_mono k le (Common.subtype_refl _)))
      (FlatDefault.concrete_width l k different y b).2)

private theorem given_l_or_k (l k j : Nat) (m : j ∈ [l,k]) : j = l ∨ j = k := by
  simpa using m

/-- Scoped default: preserving the Common depth-zero approximation,
not a rewrite of arbitrary recordDefault syntax. -/
def Envelope.defaultOther (p : Envelope ι) (l k : Nat) (different : l ≠ k)
    (fallback : (ι → Ty) → Ty) : Envelope ι where
  value e := FlatDefault.original l k (p.value e) (fallback e)
  lower := FlatDefault.original l k p.lower .top
  upper := FlatDefault.original l k p.upper .top
  brackets e := ⟨default_mono l k different (p.brackets e).1,
    default_mono l k different (p.brackets e).2⟩
  transfer := by
    intro d r Q i fresh
    cases d with
    | zero => exact ⟨id,id⟩
    | succ d =>
      let e : ι → Ty := fun _ => tagged i
      have eq (x fallback : Ty) (en : CommonFinite.Environment Row) (o : CommonFinite.Observation Row) :=
        (FlatDefault.positive_depth l k d r different x fallback en o).trans
          (by rw [flat_comparison l k d different x])
      constructor
      · intro h
        have raw : ProducerLeAt rowLe r Q (FlatRecord.flat (table l (Common.observeTy d (p.value e))) [l,k]) :=
          (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
            (producerLeAt_iff_probe _ _ _).mp h en o ((eq _ _ en o).mpr m))
        obtain ⟨fixed,old⟩ := (FlatRecord.target _ _ _ _).mp raw
        have now : ProducerLeAt rowLe r Q (FlatRecord.flat (table l (Common.observeTy d p.lower)) [l,k]) := by
          apply (FlatRecord.target _ _ _ _).mpr
          refine ⟨fixed,?_⟩
          intro j found opt
          rcases given_l_or_k l k j found with jl | jk
          · subst j
            simpa only [table,ite_eq_left rfl,ite_true] using old l found opt
          · subst j
            have step := (p.transfer d r (FieldChannels.view k Q opt) i
                (fun m => fresh (FieldChannels.view_support k Q opt m))).1
            simpa only [table,ite_eq_right (Ne.symm different)] using
              step (by simpa only [table,ite_eq_right (Ne.symm different)] using old k found opt)
        exact (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
          (producerLeAt_iff_probe _ _ _).mp now en o ((eq _ _ en o).mp m))
      · intro h
        have raw : ProducerLeAt rowLe r (FlatRecord.flat (table l (Common.observeTy d (p.value e))) [l,k]) Q :=
          (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
            (eq _ _ en o).mp ((producerLeAt_iff_probe _ _ _).mp h en o m))
        obtain ⟨fixed,old⟩ := (FlatRecord.source _ _ _ _).mp raw
        have now : ProducerLeAt rowLe r (FlatRecord.flat (table l (Common.observeTy d p.upper)) [l,k]) Q := by
          apply (FlatRecord.source _ _ _ _).mpr
          refine ⟨fixed,?_⟩
          intro j found opt xs atQ
          rcases given_l_or_k l k j found with jl | jk
          · subst j
            simpa only [table,ite_eq_left rfl,ite_true] using old l found opt xs atQ
          · subst j
            have step := (p.transfer d r (branchUnion xs) i (fun m =>
                fresh (union_support xs _ (FieldChannels.supports k Q [] opt xs atQ) m))).2
            simpa only [table,ite_eq_right (Ne.symm different)] using
              step (by simpa only [table,ite_eq_right (Ne.symm different)] using old k found opt xs atQ)
        exact (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
          (eq _ _ en o).mpr ((producerLeAt_iff_probe _ _ _).mp now en o m))

theorem Envelope.isGreatestLower (p : Envelope ι) (L : Ty) :
    (∀ e, Subtype L (p.value e)) ↔ Subtype L p.lower := by
  constructor
  · intro all d
    let Q := Common.observeTy d L
    let j := next (tags Q)
    have old := all (fun _ => tagged j) d
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp
      ((p.transfer d r Q j (next_fresh _)).1 ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp old r)))
  · intro h e
    exact Common.subtype_trans h (p.brackets e).1

theorem Envelope.isLeastUpper (p : Envelope ι) (U : Ty) :
    (∀ e, Subtype (p.value e) U) ↔ Subtype p.upper U := by
  constructor
  · intro all d
    let Q := Common.observeTy d U
    let j := next (tags Q)
    have old := all (fun _ => tagged j) d
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp
      ((p.transfer d r Q j (next_fresh _)).2 ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp old r)))
  · intro h e
    exact Common.subtype_trans (p.brackets e).2 h

end Yulang.I143.C682.ModularEnvelope
