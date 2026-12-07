import Yulang.I143CovariantChannels682

/-! Two exact payload channels for one demanded label in an arbitrary
finite query, including default/mask semantics. -/
namespace Yulang.I143.C682.FieldChannels

open Common (Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T product)
open C681.RankPackets (holds anyBranch branchUnion union_probe)
open C681.ArgumentProjection (branchMeet)
open C681.AdaptiveTags (tags)
open C681.StableTagSupport (meet_support)
open C681.UnboundedBundles (union_support)
open CovariantChannels (E O any_product any_append)

def wrap (opt : Bool) (l : Nat) (o : O) : O :=
  if opt then .optional l o else .field l o

def unknown (opt : Bool) : List (List T) := if opt then [[.top]] else []

def parts (l : Nat) : T → List Nat → Bool → List (List T)
  | .bottom, _, _ => [[]]
  | .union a b, mask, opt => product (parts l a mask opt) (parts l b mask opt)
  | .inter a b, mask, opt => parts l a mask opt ++ parts l b mask opt
  | .mask more q, mask, opt => parts l q (mask ++ more) opt
  | .emptyRecord, _, opt => unknown opt
  | .exactEmpty, mask, opt => if opt && decide (l ∉ mask) then [[]] else unknown opt
  | .record k payload tail, mask, opt =>
    if l = k ∧ k ∉ mask then [[payload]] else parts l tail mask opt ++ unknown opt
  | .recordDefault k src fallback, mask, opt =>
    (if l = k ∧ k ∉ mask then
      product (parts l src mask true) (if (parts l src mask false).isEmpty then [[fallback]] else [[]])
    else parts l src mask opt) ++ unknown opt
  | _, _, _ => []

theorem trivial_branch (xs : List (List T)) (r : Nat) (e : E) :
    anyBranch (fun u => ProbeAt rowLe r e u .trivial) xs ↔ xs ≠ [] := by
  constructor
  · rintro ⟨q,m,_⟩ h
    rw [h] at m
    cases m
  · intro h
    cases xs with
    | nil => exact False.elim (h rfl)
    | cons x xs => exact ⟨x,List.mem_cons_self,fun _ _ => CommonFinite.probeAt_trivial _ _⟩

theorem unknown_probe (opt : Bool) (r : Nat) (e : E) (o : O) :
    anyBranch (fun u => ProbeAt rowLe r e u o) (unknown opt) ↔ opt = true ∧ o = .trivial := by
  cases opt with
  | false => simp [unknown,anyBranch]
  | true =>
    suffices ProbeAt rowLe r e .top o ↔ o = .trivial by
      simpa only [unknown,anyBranch,holds,List.mem_singleton,exists_eq_left,forall_eq,true_and,ite_true]
    cases r <;> cases o <;> simp [ProbeAt,ProbeStep,MaskedProbeStep]

theorem fallback_probe (xs : List (List T)) (fallback : T) (r : Nat) (e : E) (o : O) :
    anyBranch (fun u => ProbeAt rowLe r e u o) (if xs.isEmpty then [[fallback]] else [[]]) ↔
      xs ≠ [] ∨ ProbeAt rowLe r e fallback o := by
  cases xs <;> simp [anyBranch,holds]

theorem packet_mask (l : Nat) (Q : T) (r : Nat) (e : E) (mask : List Nat) (opt : Bool) (o : O) :
    MaskedProbeAt rowLe r e mask Q (wrap opt l o) ↔ anyBranch (fun u => ProbeAt rowLe r e u o) (parts l Q mask opt) := by
  induction Q generalizing mask opt o with
  | union a b ha hb =>
    have step : MaskedProbeAt rowLe r e mask (.union a b) (wrap opt l o) ↔
        MaskedProbeAt rowLe r e mask a (wrap opt l o) ∧ MaskedProbeAt rowLe r e mask b (wrap opt l o) := by
      cases r <;> cases opt <;> rfl
    exact step.trans ((and_congr (ha _ _ _) (hb _ _ _)).trans (any_product _ _ _).symm)
  | inter a b ha hb =>
    have step : MaskedProbeAt rowLe r e mask (.inter a b) (wrap opt l o) ↔
        MaskedProbeAt rowLe r e mask a (wrap opt l o) ∨ MaskedProbeAt rowLe r e mask b (wrap opt l o) := by
      cases r <;> cases opt <;> rfl
    exact step.trans ((or_congr (ha _ _ _) (hb _ _ _)).trans (any_append _ _ _).symm)
  | mask more a ha =>
    have step : MaskedProbeAt rowLe r e mask (.mask more a) (wrap opt l o) ↔
        MaskedProbeAt rowLe r e (mask++more) a (wrap opt l o) := by
      cases r <;> cases opt <;> rfl
    exact step.trans (ha _ _ _)
  | emptyRecord =>
    rw [parts,unknown_probe]
    cases r <;> cases opt <;> simp [wrap,MaskedProbeAt,MaskedProbeStep]
  | exactEmpty =>
    by_cases fresh : l ∉ mask <;> cases opt <;> cases r <;>
      simp [wrap,parts,unknown,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,fresh]
      <;> cases o <;> simp [MaskedProbeStep]
  | record k a tail ha ht =>
    by_cases here : l = k ∧ k ∉ mask
    · rw [parts,ite_eq_left here]
      cases opt <;> cases r <;>
        simp [wrap,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,here,anyBranch,holds]
    · rw [parts,ite_eq_right here,any_append,unknown_probe,← ht]
      cases opt <;> cases r <;> simp [wrap,MaskedProbeAt,MaskedProbeStep,here]
  | recordDefault k src fallback hs hf =>
    by_cases here : l = k ∧ k ∉ mask
    · rw [parts,ite_eq_left here,any_append,unknown_probe,any_product,fallback_probe,← hs mask true o,
        ← trivial_branch _ r e,← hs mask false .trivial]
      cases opt <;> cases r <;> simp [wrap,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,here]
    · rw [parts,ite_eq_right here,any_append,unknown_probe,← hs]
      cases opt <;> cases r <;> simp [wrap,MaskedProbeAt,MaskedProbeStep,here]
  | _ =>
    cases opt <;> cases r <;>
      simp [wrap,parts,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]

theorem packet (l : Nat) (Q : T) (r : Nat) (e : E) (opt : Bool) (o : O) :
    ProbeAt rowLe r e Q (wrap opt l o) ↔ anyBranch (fun u => ProbeAt rowLe r e u o) (parts l Q [] opt) := by
  have h := packet_mask l Q r e [] opt o
  cases r <;> exact h

theorem supports (l : Nat) (Q : T) (mask : List Nat) (opt : Bool) :
    ∀ xs ∈ parts l Q mask opt, ∀ x ∈ xs, tags x ⊆ tags Q := by
  induction Q generalizing mask opt with
  | union a b ha hb =>
    intro xs found x m i present
    obtain ⟨ys,ym,h⟩ := List.mem_flatMap.mp found
    obtain ⟨zs,zm,rfl⟩ := List.mem_map.mp h
    exact (List.mem_append.mp m).elim
      (fun inA => List.mem_append_left _ (ha mask opt ys ym x inA present))
      (fun inB => List.mem_append_right _ (hb mask opt zs zm x inB present))
  | inter a b ha hb =>
    intro xs found x m i present
    exact (List.mem_append.mp found).elim
      (fun inA => List.mem_append_left _ (ha mask opt xs inA x m present))
      (fun inB => List.mem_append_right _ (hb mask opt xs inB x m present))
  | mask more q h => exact h (mask++more) opt
  | record k payload tail hp ht =>
    intro xs found x m i present
    by_cases here : l = k ∧ k ∉ mask
    · rw [parts,ite_eq_left here] at found
      have foundEq : xs = [payload] := List.mem_singleton.mp found
      subst xs
      obtain rfl : x = payload := List.mem_singleton.mp m
      exact List.mem_append_left _ present
    · simp only [parts,here,↓reduceIte,List.mem_append] at found
      rcases found with t | none
      · exact List.mem_append_right _ (ht mask opt xs t x m present)
      · cases opt <;> simp [unknown] at none
        subst xs
        obtain rfl : x = .top := List.mem_singleton.mp m
        cases present
  | recordDefault k q f hq hf =>
    intro xs found x m i present
    simp only [parts,List.mem_append] at found
    rcases found with active | none
    · by_cases here : l = k ∧ k ∉ mask
      · rw [ite_eq_left here] at active
        obtain ⟨ys,ym,h⟩ := List.mem_flatMap.mp active
        obtain ⟨zs,zm,rfl⟩ := List.mem_map.mp h
        rcases List.mem_append.mp m with y | z
        · exact List.mem_append_left _ (hq mask true ys ym x y present)
        · split at zm
          · obtain rfl : zs = [f] := List.mem_singleton.mp zm
            obtain rfl : x = f := List.mem_singleton.mp z
            exact List.mem_append_right _ present
          · obtain rfl : zs = [] := List.mem_singleton.mp zm
            cases z
      · rw [ite_eq_right here] at active
        exact List.mem_append_left _ (hq mask opt xs active x m present)
    · cases opt <;> simp [unknown] at none
      subst xs
      obtain rfl : x = .top := List.mem_singleton.mp m
      cases present
  | exactEmpty =>
    cases opt <;> by_cases h : l ∉ mask <;> simp [parts,unknown,h,tags]
  | _ => cases opt <;> simp [parts,unknown,tags]

def view (l : Nat) (Q : T) (opt : Bool) : T :=
  branchMeet ((parts l Q [] opt).map branchUnion)

theorem view_support (l : Nat) (Q : T) (opt : Bool) : tags (view l Q opt) ⊆ tags Q := by
  apply meet_support
  intro v inView
  obtain ⟨xs,found,rfl⟩ := List.mem_map.mp inView
  exact union_support xs _ (supports l Q [] opt xs found)

theorem view_probe (l : Nat) (Q : T) (r : Nat) (e : E) (opt : Bool) (o : O) :
    ProbeAt rowLe r e Q (wrap opt l o) ↔ parts l Q [] opt ≠ [] ∧ ProbeAt rowLe r e (view l Q opt) o := by
  rw [packet,view,C681.ResultView.meet_probe]
  constructor
  · rintro ⟨xs,m,h⟩
    exact ⟨(fun eq => by rw [eq] at m; cases m),
      Or.inr ⟨branchUnion xs,List.mem_map.mpr ⟨xs,m,rfl⟩,(union_probe xs r e o).mpr h⟩⟩
  · rintro ⟨gate,rfl|⟨v,has,h⟩⟩
    · exact (trivial_branch _ _ _).mpr gate
    · obtain ⟨xs,m,rfl⟩ := List.mem_map.mp has
      exact ⟨xs,m,(union_probe xs r e o).mp h⟩

theorem view_exact (l : Nat) (Q child : T) (r : Nat) (opt : Bool) :
    (∀ e o, ProbeAt rowLe r e child o → ProbeAt rowLe r e Q (wrap opt l o)) ↔
      parts l Q [] opt ≠ [] ∧ ProducerLeAt rowLe r (view l Q opt) child := by
  constructor
  · intro all
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    exact ⟨((view_probe l Q r e opt .trivial).mp (all e .trivial (CommonFinite.probeAt_trivial _ _))).1,
      (producerLeAt_iff_probe _ _ _).mpr (fun e o seen => ((view_probe l Q r e opt o).mp (all e o seen)).2)⟩
  · rintro ⟨gate,order⟩ e o seen
    exact (view_probe l Q r e opt o).mpr ⟨gate,(producerLeAt_iff_probe _ _ _).mp order e o seen⟩

def demand (l : Nat) (Q child : T) (r : Nat) (opt : Bool) : Prop :=
  ∀ xs ∈ parts l Q [] opt, ProducerLeAt rowLe r child (branchUnion xs)

theorem demand_exact (l : Nat) (Q child : T) (r : Nat) (opt : Bool) :
    (∀ e o, ProbeAt rowLe r e Q (wrap opt l o) → ProbeAt rowLe r e child o) ↔ demand l Q child r opt := by
  constructor
  · intro every xs m
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    exact every e o ((packet l Q r e opt o).mpr ⟨xs,m,(union_probe xs r e o).mp h⟩)
  · intro h e o seen
    obtain ⟨xs,m,req⟩ := (packet l Q r e opt o).mp seen
    exact (producerLeAt_iff_probe _ _ _).mp (h xs m) e o ((union_probe xs r e o).mpr req)

theorem required_own (l : Nat) (x : T) (r : Nat) (e : E) (opt : Bool) (o : O) :
    ProbeAt rowLe r e (.record l x .emptyRecord) (wrap opt l o) ↔ ProbeAt rowLe r e x o := by
  cases r <;> cases opt <;> simp [wrap,ProbeAt,ProbeStep,MaskedProbeStep]

private theorem away (l : Nat) (a b : T) (r : Nat) (e : E) (o : O)
    (off : ∀ opt p, o ≠ wrap opt l p) :
    ProbeAt rowLe r e (.record l a .emptyRecord) o ↔
      ProbeAt rowLe r e (.record l b .emptyRecord) o := by
  cases o <;> try (cases r <;> rfl)
  case field k p =>
    have neq : k ≠ l := fun h => off false p (by subst k; rfl)
    cases r <;> simp [ProbeAt,ProbeStep,MaskedProbeStep,neq]
  case optional k p =>
    have neq : k ≠ l := fun h => off true p (by subst k; rfl)
    cases r <;> simp [ProbeAt,ProbeStep,MaskedProbeStep,neq]

private theorem classify (l : Nat) (o : O) :
    (∃ opt p, o = wrap opt l p) ∨ (∀ opt p, o ≠ wrap opt l p) :=
  Classical.em _ |>.elim Or.inl (fun hn => Or.inr (fun opt p h => hn ⟨opt,p,h⟩))

private theorem top_only (r : Nat) (e : E) (o : O) (p : ProbeAt rowLe r e .top o) :
    o = .trivial := by cases r <;> cases o <;> first | rfl | contradiction

theorem required_target (Q A : T) (l r : Nat) :
    ProducerLeAt rowLe r Q (.record l A .emptyRecord) ↔
      ProducerLeAt rowLe r Q (.record l .top .emptyRecord) ∧
      ∀ opt, ProducerLeAt rowLe r (view l Q opt) A := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have both (opt : Bool) : parts l Q [] opt ≠ [] ∧ ProducerLeAt rowLe r (view l Q opt) A :=
      (view_exact l Q A r opt).mp (fun e o a => probe e (wrap opt l o) ((required_own _ _ _ _ _ _).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun opt => (both opt).2⟩
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · have only := top_only r e p ((required_own _ _ _ _ _ _).mp seen)
      subst p
      exact (view_exact l Q A r opt).mpr (both opt) e .trivial (CommonFinite.probeAt_trivial _ _)
    · exact probe e o ((away _ _ _ _ _ _ awayCase).mp seen)
  · rintro ⟨base,h⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (opt : Bool) : parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((view_probe l Q r e opt .trivial).mp
        (probe e (wrap opt l .trivial) ((required_own _ _ _ _ _ _).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (view_exact l Q A r opt).mpr ⟨gate opt,h opt⟩ e p ((required_own _ _ _ _ _ _).mp seen)
    · exact probe e o ((away _ _ _ _ _ _ awayCase).mp seen)

theorem required_source (Q A : T) (l r : Nat) :
    ProducerLeAt rowLe r (.record l A .emptyRecord) Q ↔
      ProducerLeAt rowLe r (.record l .bottom .emptyRecord) Q ∧
      ∀ opt, demand l Q A r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun opt =>
      (demand_exact l Q A r opt).mp (fun e p seen => (required_own _ _ _ _ _ _).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (required_own _ _ _ _ _ _).mpr (CommonFinite.probeAt_bottom _ _)
    · exact (away _ _ _ _ _ _ awayCase).mp (probe e o seen)
  · rintro ⟨base,h⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (required_own _ _ _ _ _ _).mpr ((demand_exact l Q A r opt).mpr (h opt) e p seen)
    · exact (away _ _ _ _ _ _ awayCase).mp (probe e o seen)

end Yulang.I143.C682.FieldChannels
