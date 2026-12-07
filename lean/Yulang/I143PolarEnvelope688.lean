import Yulang.I143AdaptiveMeet688

/-! One-sided adaptive endpoints. A union is only decomposed in an upper
comparison, and an intersection only in a lower comparison. Unsupported
opposite orientations remain untouched; there is no independence claim
for the two branches. -/
namespace Yulang.I143.C688.PolarEnvelope
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches)
open C681.RankPackets (outputs branchUnion source_arrow)
open C681.ArgumentProjection (branchMeet observeArrow)
open C681.AdaptiveTags (tags)
open C681.StableTagSupport (branch_support meet_support)
open C681.UnboundedBundles (output_support union_support source_zero)
open C679.NoFiniteProbes (tagged)
open C682.ModularEnvelope (Envelope)
open C682.NestedEnvelope (target_zero view_tags)
open C685.ArrowShape (probe_eq)

def Compare (positive : Bool) (X Q : T) (r : Nat) : Prop :=
  if positive then ProducerLeAt rowLe r X Q else ProducerLeAt rowLe r Q X

def Ordered (positive : Bool) (X bound : Ty) : Prop :=
  if positive then Subtype X bound else Subtype bound X

structure Cert (ι : Type) (positive : Bool) where
  value : (ι → Ty) → Ty
  bound : Ty
  ordered : ∀ e, Ordered positive (value e) bound
  transfer : ∀ d r (Q : T) j, j ∉ tags Q →
    Compare positive (Common.observeTy d (value (fun _ => tagged j))) Q r →
    Compare positive (Common.observeTy d bound) Q r

variable {ι : Type}
def fromBoth (p : Envelope ι) : (positive : Bool) → Cert ι positive
  | true => ⟨p.value,p.upper,fun e => (p.brackets e).2,fun d r Q j h => (p.transfer d r Q j h).2⟩
  | false => ⟨p.value,p.lower,fun e => (p.brackets e).1,fun d r Q j h => (p.transfer d r Q j h).1⟩

private theorem upper_union (r : Nat) (A B Q : T) :
    Compare true (.union A B) Q r ↔ Compare true A Q r ∧ Compare true B Q r := by
  change ProducerLeAt rowLe r (.union A B) Q ↔ _
  constructor
  · intro h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr (fun e o t => ?_),
      (producerLeAt_iff_probe _ _ _).mpr (fun e o t => ?_)⟩
    · exact (CommonFinite.probeAt_union r A B o).mp ((producerLeAt_iff_probe _ _ _).mp h e o t) |>.1
    · exact (CommonFinite.probeAt_union r A B o).mp ((producerLeAt_iff_probe _ _ _).mp h e o t) |>.2
  · rintro ⟨ha,hb⟩
    exact (producerLeAt_iff_probe _ _ _).mpr fun e o t => (CommonFinite.probeAt_union r A B o).mpr
      ⟨(producerLeAt_iff_probe _ _ _).mp ha e o t,(producerLeAt_iff_probe _ _ _).mp hb e o t⟩

private theorem lower_inter (r : Nat) (A B Q : T) :
    Compare false (.inter A B) Q r ↔ Compare false A Q r ∧ Compare false B Q r := by
  change ProducerLeAt rowLe r Q (.inter A B) ↔ _
  constructor
  · intro h
    exact ⟨(producerLeAt_iff_probe _ _ _).mpr (fun e o yes =>
      (producerLeAt_iff_probe _ _ _).mp h e o ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl yes))),
      (producerLeAt_iff_probe _ _ _).mpr (fun e o yes =>
        (producerLeAt_iff_probe _ _ _).mp h e o ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inr yes)))⟩
  · rintro ⟨ha,hb⟩
    exact (producerLeAt_iff_probe _ _ _).mpr fun e o t =>
      ((CommonFinite.probeAt_inter _ _ _ _).mp t).elim
        ((producerLeAt_iff_probe _ _ _).mp ha e o) ((producerLeAt_iff_probe _ _ _).mp hb e o)

def union (a b : Cert ι true) : Cert ι true where
  value e := .union (a.value e) (b.value e)
  bound := .union a.bound b.bound
  ordered e := Common.common_union_mono (a.ordered e) (b.ordered e)
  transfer d r Q j abs h := by
    have both := (upper_union r (Common.observeTy d (a.value (fun _ => tagged j)))
      (Common.observeTy d (b.value (fun _ => tagged j))) Q).mp h
    exact (upper_union r _ _ _).mpr ⟨a.transfer d r Q j abs both.1,b.transfer d r Q j abs both.2⟩

def inter (a b : Cert ι false) : Cert ι false where
  value e := .inter (a.value e) (b.value e)
  bound := .inter a.bound b.bound
  ordered e := Common.common_inter_mono (a.ordered e) (b.ordered e)
  transfer d r Q j abs h := by
    have both := (lower_inter r (Common.observeTy d (a.value (fun _ => tagged j)))
      (Common.observeTy d (b.value (fun _ => tagged j))) Q).mp h
    exact (lower_inter r _ _ _).mpr ⟨a.transfer d r Q j abs both.1,b.transfer d r Q j abs both.2⟩

def fn {positive : Bool} (a : Cert ι (!positive)) (b : Cert ι positive) (ri ro : Row) : Cert ι positive where
  value e := Common.arrow (a.value e) ri (b.value e) ro
  bound := Common.arrow a.bound ri b.bound ro
  ordered e := by
    cases positive
    · exact C679.ArrowJoin.arrow_mono _ _ (a.ordered e) (b.ordered e)
    · exact C679.ArrowJoin.arrow_mono _ _ (a.ordered e) (b.ordered e)
  transfer := by
    intro depth rank Q j fresh
    cases depth with
    | zero => exact id
    | succ d =>
      simp only [observeArrow]
      have fR : j ∉ tags (C681.ResultView.view Q) := fun m => fresh (view_tags Q m)
      have fH (xs : List T) (m : xs ∈ outputs Q) : j ∉ tags (branchUnion xs) :=
        fun x => fresh (union_support xs _ (fun t mt => output_support Q xs m t mt) x)
      have fL (xs : List T) (m : xs ∈ branches Q) : j ∉ tags (branchMeet xs) :=
        fun x => fresh (meet_support xs _ (fun t mt => branch_support Q xs m t mt) x)
      cases positive <;> cases rank
      · intro h
        obtain ⟨fixed,bound⟩ := (target_zero _ _ _ _ _).mp h
        exact (target_zero _ _ _ _ _).mpr ⟨fixed,b.transfer d 0 _ j fR bound⟩
      · rename_i r
        intro h
        obtain ⟨fixed,⟨xs,m,uses⟩,bound⟩ := (C681.ResultView.target_full _ _ _ _ _ _).mp h
        exact (C681.ResultView.target_full _ _ _ _ _ _).mpr ⟨fixed,
          ⟨xs,m,fun t mt => a.transfer d r t j (fun z => fresh (branch_support Q xs m t mt z)) (uses t mt)⟩,
          b.transfer d (r+1) _ j fR bound⟩
      · intro h
        obtain ⟨fixed,bound⟩ := (source_zero _ _ _ _ _).mp h
        exact (source_zero _ _ _ _ _).mpr ⟨fixed,fun xs m => b.transfer d 0 _ j (fH xs m) (bound xs m)⟩
      · rename_i r
        intro h
        obtain ⟨fixed,left,right⟩ := (source_arrow r _ _ _ _ _).mp h
        exact (source_arrow r _ _ _ _ _).mpr ⟨fixed,
          fun xs m => a.transfer d r _ j (fL xs m) (left xs m),
          fun xs m => b.transfer d (r+1) _ j (fH xs m) (right xs m)⟩

private theorem at_pair (d : Nat) (a b : Ty) :
    Common.observeTy (d+1) (Common.pair a b) = .pair (Common.observeTy d a) (Common.observeTy d b) := rfl
private theorem at_variant (d l : Nat) (a : Ty) :
    Common.observeTy (d+1) (Common.variant l a) = .variant l (Common.observeTy d a) := rfl
private theorem safeView (c : C682.CovariantChannels.Channel) (Q : T) (j : Nat) (abs : j ∉ tags Q) :
    j ∉ tags (C682.CovariantChannels.view c Q) := fun h => abs (C682.CovariantChannels.view_support c Q h)
private theorem safeDemand (c : C682.CovariantChannels.Channel) (Q : T) (j : Nat) (abs : j ∉ tags Q)
    (xs : List T) (there : xs ∈ c.branches Q) : j ∉ tags (branchUnion xs) :=
  fun h => abs (union_support xs _ (C682.CovariantChannels.supports c Q xs there) h)

def pair {positive : Bool} (a b : Cert ι positive) : Cert ι positive where
  value e := Common.pair (a.value e) (b.value e)
  bound := Common.pair a.bound b.bound
  ordered e := by cases positive <;> exact (Common.common_pair_iff _ _ _ _).mpr ⟨a.ordered e,b.ordered e⟩
  transfer := by
    intro depth r Q j abs
    cases depth with
    | zero => exact id
    | succ d =>
      simp only [at_pair]
      cases positive
      · intro h
        obtain ⟨base,left,right⟩ := (C682.CovariantChannels.pair_target _ _ _ _).mp h
        exact (C682.CovariantChannels.pair_target _ _ _ _).mpr ⟨base,
          a.transfer d r _ j (safeView .first Q j abs) left,
          b.transfer d r _ j (safeView .last Q j abs) right⟩
      · intro h
        obtain ⟨base,left,right⟩ := (C682.CovariantChannels.pair_source _ _ _ _).mp h
        exact (C682.CovariantChannels.pair_source _ _ _ _).mpr ⟨base,
          fun xs m => a.transfer d r _ j (safeDemand .first Q j abs xs m) (left xs m),
          fun xs m => b.transfer d r _ j (safeDemand .last Q j abs xs m) (right xs m)⟩

def variant (l : Nat) {positive : Bool} (a : Cert ι positive) : Cert ι positive where
  value e := Common.variant l (a.value e)
  bound := Common.variant l a.bound
  ordered e := by cases positive <;> exact (Common.common_variant_iff l _ _).mpr (a.ordered e)
  transfer := by
    intro depth r Q j abs
    cases depth with
    | zero => exact id
    | succ d =>
      simp only [at_variant]
      cases positive
      · intro h
        obtain ⟨base,sub⟩ := (C682.CovariantChannels.variant_target _ _ _ _).mp h
        exact (C682.CovariantChannels.variant_target _ _ _ _).mpr ⟨base,a.transfer d r _ j (safeView (.variant l) Q j abs) sub⟩
      · intro h
        obtain ⟨base,sub⟩ := (C682.CovariantChannels.variant_source _ _ _ _).mp h
        exact (C682.CovariantChannels.variant_source _ _ _ _).mpr ⟨base,fun xs m =>
          a.transfer d r _ j (safeDemand (.variant l) Q j abs xs m) (sub xs m)⟩

end Yulang.I143.C688.PolarEnvelope
