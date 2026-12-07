import Yulang.I143FieldChannels682

/-! Structural finite comparison of nested arrow templates, without
fixing the overall observation rank or assuming independence of
repeated binder assignments. -/
namespace Yulang.I143.C682.NestedEnvelope

open Common (Ty Row Subtype arrow rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches accepts)
open C681.ArgumentProjection (branchMeet observeArrow outer_exact)
open C681.RankPackets (outputs branchUnion low high)
open C681.AdaptiveTags (tags next next_fresh)
open C681.StableTagSupport (branch_support meet_support)
open C681.UnboundedBundles (output_support union_support)
open C679.NoFiniteProbes (tagged)

inductive Template (ι : Type) where
  | hole : ι → Template ι
  | fixed : Ty → Template ι
  | pair : Template ι → Template ι → Template ι
  | variant : Nat → Template ι → Template ι
  | required : Nat → Template ι → Template ι
  | fn : Template ι → Row → Template ι → Row → Template ι

variable {ι : Type}

def eval (e : ι → Ty) : Template ι → Ty
  | .hole i => e i
  | .fixed t => t
  | .pair a b => Common.pair (eval e a) (eval e b)
  | .variant l a => Common.variant l (eval e a)
  | .required l a => Common.required l (eval e a)
  | .fn a ri b ro => arrow (eval e a) ri (eval e b) ro

def extreme (positive : Bool) : Template ι → Ty
  | .hole _ => if positive then .top else .bottom
  | .fixed t => t
  | .pair a b => Common.pair (extreme positive a) (extreme positive b)
  | .variant l a => Common.variant l (extreme positive a)
  | .required l a => Common.required l (extreme positive a)
  | .fn a ri b ro => arrow (extreme (!positive) a) ri (extreme positive b) ro

theorem brackets (s : Template ι) (e : ι → Ty) :
    Subtype (extreme false s) (eval e s) ∧ Subtype (eval e s) (extreme true s) := by
  induction s with
  | hole i => exact ⟨CommonEffectTypeNormalisation.bottom_subtype _,CommonEffectTypeNormalisation.subtype_top _⟩
  | fixed t => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  | pair a b ha hb =>
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ha.1,hb.1⟩,(Common.common_pair_iff _ _ _ _).mpr ⟨ha.2,hb.2⟩⟩
  | variant l a ha =>
    exact ⟨(Common.common_variant_iff _ _ _).mpr ha.1,(Common.common_variant_iff _ _ _).mpr ha.2⟩
  | required l a ha =>
    exact ⟨Common.common_record_mono l ha.1 (Common.subtype_refl _),
      Common.common_record_mono l ha.2 (Common.subtype_refl _)⟩
  | fn a ri b ro ha hb =>
    exact ⟨C679.ArrowJoin.arrow_mono _ _ ha.2 hb.1,C679.ArrowJoin.arrow_mono _ _ ha.1 hb.2⟩

theorem view_tags (Q : T) : tags (C681.ResultView.view Q) ⊆ tags Q := by
  apply meet_support
  intro u found
  obtain ⟨xs,m,rfl⟩ := List.mem_map.mp found
  exact union_support _ _ (fun x h => output_support Q xs m x h)

theorem target_zero (Q A R : T) (ri ro : Row) :
    ProducerLeAt rowLe 0 Q (.arrow A ri R ro) ↔
      ProducerLeAt rowLe 0 Q (.arrow .bottom ri .top ro) ∧
      ProducerLeAt rowLe 0 (C681.ResultView.view Q) R := by
  constructor
  · intro h
    have hprobe := (producerLeAt_iff_probe _ _ _).mp h
    have demand := (C681.ResultView.result_order Q R 0).mp
      (fun e obs hR => hprobe e (.arrowResult obs) hR)
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,demand.2⟩
    intro e obs seen
    cases obs <;> try exact hprobe e _ seen
    case arrowResult o =>
      have eq : o = .trivial := by cases o <;> first | rfl | contradiction
      subst o
      exact hprobe e (.arrowResult .trivial) (by change ProbeAt rowLe 0 e R .trivial; exact CommonFinite.probeAt_trivial _ _)
  · rintro ⟨fixed,can⟩
    have hprobe := (producerLeAt_iff_probe _ _ _).mp fixed
    have nonempty : outputs Q ≠ [] := by
      let e : CommonFinite.Environment Row := ⟨fun _ => .top,fun _ => []⟩
      exact ((C681.ResultView.probe Q 0 e .trivial).mp
        (hprobe e (.arrowResult .trivial) True.intro)).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e obs seen
    cases obs <;> try exact hprobe e _ seen
    case arrowResult o =>
      exact ((C681.ResultView.result_order Q R 0).mpr ⟨nonempty,can⟩) e o seen

private theorem observePair (depth : Nat) (a b : Ty) :
    Common.observeTy (depth+1) (Common.pair a b) =
      .pair (Common.observeTy depth a) (Common.observeTy depth b) := rfl

private theorem observeVariant (depth tag : Nat) (a : Ty) :
    Common.observeTy (depth+1) (Common.variant tag a) =
      .variant tag (Common.observeTy depth a) := rfl

private theorem observeRequired (depth label : Nat) (a : Ty) :
    Common.observeTy (depth+1) (Common.required label a) =
      .record label (Common.observeTy depth a) .emptyRecord := rfl

private theorem packetFresh (c : CovariantChannels.Channel) (Q : T) (i : Nat)
    (fresh : i ∉ tags Q) (xs : List T) (m : xs ∈ c.branches Q) :
    i ∉ tags (branchUnion xs) :=
  fun h => fresh (union_support xs _ (CovariantChannels.supports c Q xs m) h)

/-- In the finite query, every occurrence receives the same fresh tag.
Nevertheless the comparison transfers to the lower/upper envelopes
where signs at all occurrences are chosen independently. -/
theorem finite (s : Template ι) (depth rank : Nat) (Q : T) (i : Nat) (fresh : i ∉ tags Q) :
    (ProducerLeAt rowLe rank Q (Common.observeTy depth (eval (fun _ => tagged i) s)) →
        ProducerLeAt rowLe rank Q (Common.observeTy depth (extreme false s))) ∧
    (ProducerLeAt rowLe rank (Common.observeTy depth (eval (fun _ => tagged i) s)) Q →
        ProducerLeAt rowLe rank (Common.observeTy depth (extreme true s)) Q) := by
  induction s generalizing depth rank Q with
  | hole k =>
    simp only [eval,extreme,Bool.false_eq_true,↓reduceIte,C681.CandidateCheck.chosen_tag]
    exact ⟨C681.FreshUniversal.lower_from_fresh _ _ _ _ _ fresh,
      C681.FreshUniversal.upper_from_fresh _ _ _ _ _ fresh⟩
  | fixed t => exact ⟨id,id⟩
  | pair a b ha hb =>
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [eval,extreme,observePair]
      constructor
      · intro h
        obtain ⟨base,pa,pb⟩ := (CovariantChannels.pair_target _ _ _ _).mp h
        exact (CovariantChannels.pair_target _ _ _ _).mpr ⟨base,
          (ha d rank _ (fun m => fresh (CovariantChannels.view_support .first Q m))).1 pa,
          (hb d rank _ (fun m => fresh (CovariantChannels.view_support .last Q m))).1 pb⟩
      · intro h
        obtain ⟨base,pa,pb⟩ := (CovariantChannels.pair_source _ _ _ _).mp h
        exact (CovariantChannels.pair_source _ _ _ _).mpr ⟨base,
          fun xs m => (ha d rank _ (packetFresh .first Q i fresh xs m)).2 (pa xs m),
          fun xs m => (hb d rank _ (packetFresh .last Q i fresh xs m)).2 (pb xs m)⟩
  | variant l a ha =>
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [eval,extreme,observeVariant]
      constructor
      · intro h
        obtain ⟨base,pa⟩ := (CovariantChannels.variant_target _ _ _ _).mp h
        exact (CovariantChannels.variant_target _ _ _ _).mpr ⟨base,
          (ha d rank _ (fun m => fresh (CovariantChannels.view_support (.variant l) Q m))).1 pa⟩
      · intro h
        obtain ⟨base,pa⟩ := (CovariantChannels.variant_source _ _ _ _).mp h
        exact (CovariantChannels.variant_source _ _ _ _).mpr ⟨base,
          fun xs m => (ha d rank _ (packetFresh (.variant l) Q i fresh xs m)).2 (pa xs m)⟩
  | required l a ha =>
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [eval,extreme,observeRequired]
      constructor
      · intro h
        obtain ⟨base,pa⟩ := (FieldChannels.required_target _ _ _ _).mp h
        exact (FieldChannels.required_target _ _ _ _).mpr ⟨base,fun opt =>
          (ha d rank _ (fun m => fresh (FieldChannels.view_support l Q opt m))).1 (pa opt)⟩
      · intro h
        obtain ⟨base,pa⟩ := (FieldChannels.required_source _ _ _ _).mp h
        exact (FieldChannels.required_source _ _ _ _).mpr ⟨base,fun opt xs m =>
          (ha d rank _ (fun x => fresh (union_support xs _ (FieldChannels.supports l Q [] opt xs m) x))).2
            (pa opt xs m)⟩
  | fn a ri b ro ha hb =>
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [eval,extreme,Bool.not_false,Bool.not_true,observeArrow]
      have fResult : i ∉ tags (C681.ResultView.view Q) := fun h => fresh (view_tags Q h)
      have fHigh (xs : List T) (m : xs ∈ outputs Q) : i ∉ tags (branchUnion xs) :=
        fun h => fresh (union_support xs _ (fun x mem => output_support Q xs m x mem) h)
      have fLow (xs : List T) (m : xs ∈ branches Q) : i ∉ tags (branchMeet xs) :=
        fun h => fresh (meet_support xs _ (fun x mem => branch_support Q xs m x mem) h)
      cases rank with
      | zero =>
        constructor
        · intro h
          obtain ⟨f,vr⟩ := (target_zero _ _ _ _ _).mp h
          exact (target_zero _ _ _ _ _).mpr ⟨f,(hb d 0 _ fResult).1 vr⟩
        · intro h
          obtain ⟨f,vr⟩ := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp h
          exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
            ⟨f,fun xs m => (hb d 0 _ (fHigh xs m)).2 (vr xs m)⟩
      | succ r =>
        constructor
        · intro h
          obtain ⟨f,⟨xs,m,demand⟩,res⟩ := (C681.ResultView.target_full _ _ _ _ _ _).mp h
          apply (C681.ResultView.target_full _ _ _ _ _ _).mpr
          refine ⟨f,⟨xs,m,?_⟩,(hb d (r+1) _ fResult).1 res⟩
          intro x mem
          exact (ha d r x (fun bad => fresh (branch_support Q xs m x mem bad))).2 (demand x mem)
        · intro h
          obtain ⟨f,da,db⟩ := (C681.RankPackets.source_arrow r _ _ _ _ _).mp h
          exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr
            ⟨f,fun xs m => (ha d r _ (fLow xs m)).1 (da xs m),
                fun xs m => (hb d (r+1) _ (fHigh xs m)).2 (db xs m)⟩

/-- Actual least upper in Common, for any outward bound U. -/
theorem concrete_upper (s : Template ι) (U : Ty) :
    (∀ e, Subtype (eval e s) U) ↔ Subtype (extreme true s) U := by
  constructor
  · intro all d
    let Q := Common.observeTy d U
    let i := next (tags Q)
    have adapt := all (fun _ => tagged i) d
    apply (CommonFinite.producerLe_iff_probe _ _).mpr
    intro rank
    exact (producerLeAt_iff_probe _ _ _).mp
      ((finite s d rank Q i (next_fresh _)).2
        ((producerLeAt_iff_probe _ _ _).mpr ((CommonFinite.producerLe_iff_probe _ _).mp adapt rank)))
  · intro bound e
    exact Common.subtype_trans (brackets s e).2 bound

/-- Actual greatest lower in Common, retaining all binder sharing. -/
theorem concrete_lower (s : Template ι) (L : Ty) :
    (∀ e, Subtype L (eval e s)) ↔ Subtype L (extreme false s) := by
  constructor
  · intro all d
    let Q := Common.observeTy d L
    let i := next (tags Q)
    have adapt := all (fun _ => tagged i) d
    apply (CommonFinite.producerLe_iff_probe _ _).mpr
    intro rank
    exact (producerLeAt_iff_probe _ _ _).mp
      ((finite s d rank Q i (next_fresh _)).1
        ((producerLeAt_iff_probe _ _ _).mpr ((CommonFinite.producerLe_iff_probe _ _).mp adapt rank)))
  · intro bound e
    exact Common.subtype_trans bound (brackets s e).1

/-- Each distinct hole index may be assigned independently, but each
index must retain its assignment at every repeated occurrence. This
family of real arrows has the displayed least upper in Common. -/
theorem concrete_outer_least (s : Template ι) (U R : Ty) (ri ro : Row) :
    (∀ e, Subtype (arrow (eval e s) ri R ro) U) ↔
      Subtype (arrow (extreme false s) ri R ro) U := by
  constructor
  · intro all
    apply (outer_exact U _ R ri ro).mpr
    refine ⟨((outer_exact U _ R ri ro).mp (all fun _ => .top)).1,?_⟩
    intro d r xs m
    let Q := branchMeet xs
    let i := next (tags Q)
    have atTag := ((outer_exact U _ R ri ro).mp (all fun _ => tagged i)).2 d r xs m
    exact (finite s d r Q i (next_fresh _)).1 atTag
  · intro env e
    exact Common.subtype_trans
      (C679.ArrowJoin.arrow_mono _ _ (brackets s e).1 (Common.subtype_refl _)) env

end Yulang.I143.C682.NestedEnvelope
