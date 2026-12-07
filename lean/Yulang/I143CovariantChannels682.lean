import Yulang.I143ResultView681

/-! Exact decomposition of pair and same-tag variant probes. The
nonempty gate is kept separately when projecting to a child type. -/
namespace Yulang.I143.C682.CovariantChannels

open Common (Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt
  producerLeAt_iff_probe)
open C681.Rectangles (T product)
open C681.RankPackets (holds anyBranch branchUnion union_probe)
open C681.ArgumentProjection (branchMeet)
open C681.AdaptiveTags (tags)
open C681.StableTagSupport (meet_support)
open C681.UnboundedBundles (union_support)

inductive Channel where
  | first | last | variant (label : Nat)

abbrev E := CommonFinite.Environment Row
abbrev O := CommonFinite.Observation Row

def Channel.wrap : Channel → O → O
  | .first => .pairFirst
  | .last => .pairLast
  | .variant l => .variant l

def Channel.branches (c : Channel) : T → List (List T)
  | .bottom => [[]]
  | .union a b => product (c.branches a) (c.branches b)
  | .inter a b => c.branches a ++ c.branches b
  | .mask _ t => c.branches t
  | .pair a b => match c with
    | .first => [[a]]
    | .last => [[b]]
    | _ => []
  | .variant l p => match c with
    | .variant k => if l = k then [[p]] else []
    | _ => []
  | _ => []

theorem any_product (p : T → Prop) (a b : List (List T)) :
    anyBranch p (product a b) ↔ anyBranch p a ∧ anyBranch p b := by
  constructor
  · rintro ⟨C,found,valid⟩
    obtain ⟨l,lm,h⟩ := List.mem_flatMap.mp found
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨l,lm,fun x m => valid x (List.mem_append_left _ m)⟩,
      ⟨r,rm,fun x m => valid x (List.mem_append_right _ m)⟩⟩
  · rintro ⟨⟨l,lm,left⟩,⟨r,rm,right⟩⟩
    exact ⟨l++r,List.mem_flatMap.mpr ⟨l,lm,List.mem_map.mpr ⟨r,rm,rfl⟩⟩,
      fun x m => (List.mem_append.mp m).elim (left x) (right x)⟩

theorem any_append (p : T → Prop) (a b : List (List T)) :
    anyBranch p (a++b) ↔ anyBranch p a ∨ anyBranch p b := by
  constructor
  · rintro ⟨C,found,v⟩
    exact (List.mem_append.mp found).elim (fun m => Or.inl ⟨C,m,v⟩) (fun m => Or.inr ⟨C,m,v⟩)
  · rintro (⟨C,m,v⟩|⟨C,m,v⟩)
    · exact ⟨C,List.mem_append_left _ m,v⟩
    · exact ⟨C,List.mem_append_right _ m,v⟩

theorem packet_mask (c : Channel) (Q : T) (r : Nat) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden Q (c.wrap o) ↔ anyBranch (fun p => ProbeAt rowLe r e p o) (c.branches Q) := by
  induction Q generalizing hidden with
  | union a b ha hb =>
    have split : MaskedProbeAt rowLe r e hidden (.union a b) (c.wrap o) ↔
        MaskedProbeAt rowLe r e hidden a (c.wrap o) ∧ MaskedProbeAt rowLe r e hidden b (c.wrap o) := by
      cases r <;> cases c <;> rfl
    exact split.trans ((and_congr (ha _) (hb _)).trans (any_product _ _ _).symm)
  | inter a b ha hb =>
    have split : MaskedProbeAt rowLe r e hidden (.inter a b) (c.wrap o) ↔
        MaskedProbeAt rowLe r e hidden a (c.wrap o) ∨ MaskedProbeAt rowLe r e hidden b (c.wrap o) := by
      cases r <;> cases c <;> rfl
    exact split.trans ((or_congr (ha _) (hb _)).trans (any_append _ _ _).symm)
  | mask more a ha =>
    have pushed : MaskedProbeAt rowLe r e hidden (.mask more a) (c.wrap o) ↔
        MaskedProbeAt rowLe r e (hidden++more) a (c.wrap o) := by
      cases r <;> cases c <;> rfl
    exact pushed.trans (ha _)
  | variant l p _ =>
    cases c with
    | first | last => cases r <;>
        simp [Channel.wrap,Channel.branches,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]
    | variant k =>
      by_cases eq : l = k <;> cases r <;>
        simp [Channel.wrap,Channel.branches,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,eq]
  | _ =>
    cases c <;> cases r <;>
      simp [Channel.wrap,Channel.branches,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]

theorem packet (c : Channel) (Q : T) (r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e Q (c.wrap o) ↔ anyBranch (fun p => ProbeAt rowLe r e p o) (c.branches Q) := by
  have h := packet_mask c Q r e [] o
  cases r <;> exact h

theorem supports (c : Channel) (Q : T) :
    ∀ xs ∈ c.branches Q, ∀ x ∈ xs, tags x ⊆ tags Q := by
  induction Q with
  | union a b ha hb =>
    intro xs h x m k t
    obtain ⟨l,lm,e⟩ := List.mem_flatMap.mp h
    obtain ⟨b',bm,rfl⟩ := List.mem_map.mp e
    exact (List.mem_append.mp m).elim
      (fun left => List.mem_append_left _ (ha l lm x left t))
      (fun right => List.mem_append_right _ (hb b' bm x right t))
  | inter a b ha hb =>
    intro xs h x m k t
    exact (List.mem_append.mp h).elim
      (fun left => List.mem_append_left _ (ha xs left x m t))
      (fun right => List.mem_append_right _ (hb xs right x m t))
  | mask _ a ha => exact ha
  | pair a b _ _ =>
    cases c with
    | first =>
      rintro xs h x m i t
      simp only [Channel.branches,List.mem_singleton] at h
      subst xs
      simp only [List.mem_singleton] at m
      subst x
      exact List.mem_append_left _ t
    | last =>
      rintro xs h x m i t
      simp only [Channel.branches,List.mem_singleton] at h
      subst xs
      simp only [List.mem_singleton] at m
      subst x
      exact List.mem_append_right _ t
    | variant => simp [Channel.branches]
  | variant l p _ =>
    cases c with
    | first | last => simp [Channel.branches]
    | variant k =>
      by_cases e : l = k
      · simp only [Channel.branches,e,↓reduceIte,List.mem_singleton,tags]
        rintro xs rfl x h i t
        obtain rfl : x = p := List.mem_singleton.mp h
        exact List.mem_cons_of_mem _ t
      · simp [Channel.branches,e]
  | _ => simp [Channel.branches]

def view (c : Channel) (Q : T) : T :=
  branchMeet ((c.branches Q).map branchUnion)

theorem view_support (c : Channel) (Q : T) : tags (view c Q) ⊆ tags Q := by
  apply meet_support
  intro v inView
  obtain ⟨xs,found,rfl⟩ := List.mem_map.mp inView
  exact union_support xs _ (supports c Q xs found)

theorem view_probe (c : Channel) (Q : T) (r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e Q (c.wrap o) ↔ c.branches Q ≠ [] ∧ ProbeAt rowLe r e (view c Q) o := by
  rw [packet,view,C681.ResultView.meet_probe]
  constructor
  · rintro ⟨xs,m,h⟩
    exact ⟨(fun eq => by rw [eq] at m; cases m),Or.inr ⟨branchUnion xs,List.mem_map.mpr ⟨xs,m,rfl⟩,(union_probe xs r e o).mpr h⟩⟩
  · rintro ⟨gate,rfl|⟨v,has,h⟩⟩
    · cases eq : c.branches Q with
      | nil => exact False.elim (gate eq)
      | cons t rest => exact ⟨t,List.mem_cons_self,fun _ _ => CommonFinite.probeAt_trivial _ _⟩
    · obtain ⟨xs,m,rfl⟩ := List.mem_map.mp has
      exact ⟨xs,m,(union_probe xs r e o).mp h⟩

theorem view_exact (c : Channel) (Q child : T) (r : Nat) :
    (∀ e o, ProbeAt rowLe r e child o → ProbeAt rowLe r e Q (c.wrap o)) ↔
      c.branches Q ≠ [] ∧ ProducerLeAt rowLe r (view c Q) child := by
  constructor
  · intro all
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    exact ⟨((view_probe c Q r e .trivial).mp (all e .trivial (CommonFinite.probeAt_trivial _ _))).1,
      (producerLeAt_iff_probe _ _ _).mpr (fun e o seen => ((view_probe c Q r e o).mp (all e o seen)).2)⟩
  · rintro ⟨gate,order⟩ e o seen
    exact (view_probe c Q r e o).mpr ⟨gate,(producerLeAt_iff_probe _ _ _).mp order e o seen⟩

def demand (c : Channel) (Q child : T) (r : Nat) : Prop :=
  ∀ xs ∈ c.branches Q, ProducerLeAt rowLe r child (branchUnion xs)

theorem demand_exact (c : Channel) (Q child : T) (r : Nat) :
    (∀ e o, ProbeAt rowLe r e Q (c.wrap o) → ProbeAt rowLe r e child o) ↔ demand c Q child r := by
  constructor
  · intro every xs m
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    exact every e o ((packet c Q r e o).mpr ⟨xs,m,(union_probe xs r e o).mp h⟩)
  · intro h e o seen
    obtain ⟨xs,m,req⟩ := (packet c Q r e o).mp seen
    exact (producerLeAt_iff_probe _ _ _).mp (h xs m) e o ((union_probe xs r e o).mpr req)

theorem pair_target (Q A B : T) (r : Nat) :
    ProducerLeAt rowLe r Q (.pair A B) ↔
      ProducerLeAt rowLe r Q (.pair .top .top) ∧
      ProducerLeAt rowLe r (view .first Q) A ∧ ProducerLeAt rowLe r (view .last Q) B := by
  constructor
  · intro h
    have p := (producerLeAt_iff_probe _ _ _).mp h
    have f := (view_exact .first Q A r).mp (fun e o a =>
      p e (.pairFirst o) ((CommonFinite.probeAt_pairFirst r A B o).mpr a))
    have g := (view_exact .last Q B r).mp (fun e o a =>
      p e (.pairLast o) ((CommonFinite.probeAt_pairLast r A B o).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,f.2,g.2⟩
    intro e o seen
    cases o <;> try (apply p e _; cases r <;> exact seen)
    case pairFirst k =>
      have trivial : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
      subst k
      exact (view_exact .first Q A r).mpr f e .trivial (CommonFinite.probeAt_trivial _ _)
    case pairLast k =>
      have trivial : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
      subst k
      exact (view_exact .last Q B r).mpr g e .trivial (CommonFinite.probeAt_trivial _ _)
  · rintro ⟨basis,left,right⟩
    have p := (producerLeAt_iff_probe _ _ _).mp basis
    have f : Channel.branches .first Q ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((view_probe .first Q r e .trivial).mp
        (p e (.pairFirst .trivial) ((CommonFinite.probeAt_pairFirst r .top .top .trivial).mpr
          (CommonFinite.probeAt_trivial _ _)))).1
    have g : Channel.branches .last Q ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((view_probe .last Q r e .trivial).mp
        (p e (.pairLast .trivial) ((CommonFinite.probeAt_pairLast r .top .top .trivial).mpr
          (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases o <;> try (apply p e _; cases r <;> exact h)
    case pairFirst k =>
      exact (view_exact .first Q A r).mpr ⟨f,left⟩ e k
        ((CommonFinite.probeAt_pairFirst r A B k).mp h)
    case pairLast k =>
      exact (view_exact .last Q B r).mpr ⟨g,right⟩ e k
        ((CommonFinite.probeAt_pairLast r A B k).mp h)

theorem pair_source (Q A B : T) (r : Nat) :
    ProducerLeAt rowLe r (.pair A B) Q ↔
      ProducerLeAt rowLe r (.pair .bottom .bottom) Q ∧
      demand .first Q A r ∧ demand .last Q B r := by
  constructor
  · intro h
    have p := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,(demand_exact .first Q A r).mp ?_,
      (demand_exact .last Q B r).mp ?_⟩
    · intro e o seen
      cases o <;> try (have z := p e _ seen; cases r <;> exact z)
      case pairFirst k =>
        exact (CommonFinite.probeAt_pairFirst r .bottom .bottom k).mpr (CommonFinite.probeAt_bottom _ _)
      case pairLast k =>
        exact (CommonFinite.probeAt_pairLast r .bottom .bottom k).mpr (CommonFinite.probeAt_bottom _ _)
    · exact fun e o seen => (CommonFinite.probeAt_pairFirst r A B o).mp (p e (.pairFirst o) seen)
    · exact fun e o seen => (CommonFinite.probeAt_pairLast r A B o).mp (p e (.pairLast o) seen)
  · rintro ⟨basis,left,right⟩
    have p := (producerLeAt_iff_probe _ _ _).mp basis
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases o <;> try (have z := p e _ h; cases r <;> exact z)
    case pairFirst k =>
      exact (CommonFinite.probeAt_pairFirst r A B k).mpr ((demand_exact .first Q A r).mpr left e k h)
    case pairLast k =>
      exact (CommonFinite.probeAt_pairLast r A B k).mpr ((demand_exact .last Q B r).mpr right e k h)

theorem variant_probe (r : Nat) (e : E) (l k : Nat) (x : T) (o : O) :
    ProbeAt rowLe r e (.variant l x) (.variant k o) ↔ l = k ∧ ProbeAt rowLe r e x o := by
  cases r <;> rfl

theorem variant_target (Q A : T) (label r : Nat) :
    ProducerLeAt rowLe r Q (.variant label A) ↔
      ProducerLeAt rowLe r Q (.variant label .top) ∧
      ProducerLeAt rowLe r (view (.variant label) Q) A := by
  constructor
  · intro h
    have p := (producerLeAt_iff_probe _ _ _).mp h
    have f := (view_exact (.variant label) Q A r).mp (fun e o a =>
      p e (.variant label o) ((variant_probe r e label label A o).mpr ⟨rfl,a⟩))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,f.2⟩
    intro e o seen
    cases o <;> try (apply p e _; cases r <;> exact seen)
    case variant k inner =>
      obtain ⟨rfl,v⟩ := (variant_probe r e label k .top inner).mp seen
      have eq : inner = .trivial := by cases r <;> cases inner <;> first | rfl | contradiction
      subst inner
      exact (view_exact (.variant label) Q A r).mpr f e .trivial (CommonFinite.probeAt_trivial _ _)
  · rintro ⟨basis,order⟩
    have p := (producerLeAt_iff_probe _ _ _).mp basis
    have gate : Channel.branches (.variant label) Q ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((view_probe (.variant label) Q r e .trivial).mp
        (p e (.variant label .trivial) ((variant_probe r e label label .top .trivial).mpr
          ⟨rfl,CommonFinite.probeAt_trivial _ _⟩))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases o <;> try (apply p e _; cases r <;> exact h)
    case variant k inner =>
      obtain ⟨rfl,seen⟩ := (variant_probe r e label k A inner).mp h
      exact (view_exact (.variant label) Q A r).mpr ⟨gate,order⟩ e inner seen

theorem variant_source (Q A : T) (label r : Nat) :
    ProducerLeAt rowLe r (.variant label A) Q ↔
      ProducerLeAt rowLe r (.variant label .bottom) Q ∧ demand (.variant label) Q A r := by
  constructor
  · intro h
    have p := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,(demand_exact (.variant label) Q A r).mp ?_⟩
    · intro e o seen
      cases o <;> try (have z := p e _ seen; cases r <;> exact z)
      case variant k inner =>
        exact (variant_probe r e label k .bottom inner).mpr
          ⟨((variant_probe r e label k A inner).mp (p e (.variant k inner) seen)).1,
            CommonFinite.probeAt_bottom _ _⟩
    · exact fun e o seen => ((variant_probe r e label label A o).mp (p e (.variant label o) seen)).2
  · rintro ⟨basis,test⟩
    have p := (producerLeAt_iff_probe _ _ _).mp basis
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases o <;> try (have z := p e _ h; cases r <;> exact z)
    case variant k inner =>
      obtain ⟨rfl,_⟩ := (variant_probe r e label k .bottom inner).mp (p e (.variant k inner) h)
      exact (variant_probe r e label label A inner).mpr
        ⟨rfl,(demand_exact (.variant label) Q A r).mpr test e inner h⟩

end Yulang.I143.C682.CovariantChannels
