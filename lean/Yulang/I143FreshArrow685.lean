import Yulang.I143RankOne685

/-! A variant unavailable at the surface of a finite type can only be
observed through a bottom branch. Such a branch observes every probe. -/
namespace Yulang.I143.C685.FreshArrow
open ArrowShape
open Common (Row Ty rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags tagAt tagAt_eq swap swap_twice swap_right)
open C681.TagEquivariance (ty head environment observation)
open ProducerContextual (Head)

private theorem forces_step (t : T) (i : Nat) (fresh : i ∉ tags t)
    (e e' : E) (a b : T → T → Prop) (hidden hidden' : List Nat) (o : O)
    (h : MaskedProbeStep rowLe e a hidden t (.variant i .trivial)) :
    MaskedProbeStep rowLe e' b hidden' t o := by
  induction t generalizing hidden hidden' with
  | union l r il ir =>
    have fl : i ∉ tags l := fun m => fresh (List.mem_append_left _ m)
    have fr : i ∉ tags r := fun m => fresh (List.mem_append_right _ m)
    have hh : MaskedProbeStep rowLe e a hidden l (.variant i .trivial) ∧
        MaskedProbeStep rowLe e a hidden r (.variant i .trivial) := h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ⟨il fl _ _ hh.1,ir fr _ _ hh.2⟩
  | inter l r il ir =>
    have fl : i ∉ tags l := fun m => fresh (List.mem_append_left _ m)
    have fr : i ∉ tags r := fun m => fresh (List.mem_append_right _ m)
    have hh : MaskedProbeStep rowLe e a hidden l (.variant i .trivial) ∨
        MaskedProbeStep rowLe e a hidden r (.variant i .trivial) := h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact hh.elim (fun m => Or.inl (il fl _ _ m)) (fun m => Or.inr (ir fr _ _ m))
  | mask more q ih =>
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ih fresh _ _ h
  | bottom => cases o <;> trivial
  | variant k q =>
    have e : k = i := h.1
    exact False.elim (fresh (e ▸ List.mem_cons_self))
  | _ => contradiction

theorem forces (t : T) (i r : Nat) (e : E) (fresh : i ∉ tags t)
    (h : ProbeAt rowLe r e t (.variant i .trivial)) :
    ProducerLeAt rowLe r t .bottom := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e' o _
  rw [probe_eq] at h ⊢
  exact forces_step t i fresh e e' _ _ [] [] o h

theorem tags_rename (f : Nat → Nat) (t : T) :
    tags (ty f t) = (tags t).map f := by
  induction t <;> simp [tags,ty, *]

private theorem swapped_index {i j x : Nat} (eq : swap i j x = i) : x = j := by
  have a := congrArg (swap i j) eq
  rwa [swap_twice, C681.AdaptiveTags.swap_left] at a

theorem no_swapped_tag (i j : Nat) (t : T) (fresh : j ∉ tags t) :
    i ∉ tags (ty (swap i j) t) := by
  rw [tags_rename]
  intro found
  obtain ⟨x,h,same⟩ := List.mem_map.mp found
  exact fresh (swapped_index same ▸ h)

theorem no_swapped_role (i j : Nat) (roles : List Head) (fresh : Head.variant j ∉ roles) :
    Head.variant i ∉ roles.map (head (swap i j)) := by
  intro found
  obtain ⟨x,h,same⟩ := List.mem_map.mp found
  cases x <;> try contradiction
  case variant k =>
    change Head.variant (swap i j k) = Head.variant i at same
    exact fresh (swapped_index (Head.variant.inj same) ▸ h)

def marked (i : Nat) : Ty :=
  .inter (C679.NoFiniteProbes.tagged i) (Common.arrow (C679.NoFiniteProbes.tagged i) rowEmpty .top rowAll)

def output (d : Nat) : T := if d = 0 then .bottom else .top
def markIn (d i : Nat) : T := match d with | 0 => .bottom | d+1 => tagAt d i

theorem marked_eq (d i : Nat) :
    Common.observeTy d (marked i) =
      .inter (tagAt d i) (.arrow (markIn d i) rowEmpty (output d) rowAll) := by
  cases d <;> rfl

theorem weak_eq (d : Nat) :
    Common.observeTy d weak = .arrow .bottom rowEmpty (output d) rowAll := by
  cases d <;> rfl

def roleTags (rs : List Head) : List Nat :=
  rs.filterMap fun h => match h with | .variant k => some k | _ => none

theorem in_roleTags (j : Nat) (rs : List Head) (hit : Head.variant j ∈ rs) :
    j ∈ roleTags rs := by
  exact List.mem_filterMap.mpr ⟨_,hit,rfl⟩

def used (e : E) : O → List Nat
  | .role n => roleTags (e.roles n)
  | .variant b _ => [b]
  | .arrowArgument k => tags (e.types k)
  | _ => []

def cleared (i : Nat) (e : E) : O → Prop
  | .role n => Head.variant i ∉ e.roles n
  | .variant k _ => k ≠ i
  | .arrowArgument k => i ∉ tags (e.types k)
  | _ => True

theorem renamed_cleared (i j : Nat) (e : E) (o : O) (new : j ∉ used e o) :
    cleared i (environment (swap i j) e) (observation (swap i j) o) := by
  cases o <;> try trivial
  case role n => exact no_swapped_role i j _ (fun m => new (in_roleTags j _ m))
  case variant k _ =>
    exact fun h => new (by simpa only [used,List.mem_singleton] using (swapped_index h).symm)
  case arrowArgument k => exact no_swapped_tag i j _ new

private theorem argument_clear (r d i : Nat) (p : T) (f : i ∉ tags p)
    (h : atStep r p (markIn d i)) : atStep r p .bottom := by
  cases d with
  | zero => exact h
  | succ d =>
    cases r with
    | zero => trivial
    | succ r =>
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      have mark : ProbeAt rowLe r e (tagAt d i) (.variant i .trivial) := by
        rw [tagAt_eq,probe_eq]
        exact ⟨rfl,by cases d <;> trivial⟩
      have test : ProbeAt rowLe r e p (.variant i .trivial) := h e _ mark
      exact (producerLeAt_iff_probe _ _ _).mp (forces p i r e f test)

theorem marked_clean (d r i : Nat) (e : E) (o : O) (c : cleared i e o)
    (h : ProbeAt rowLe r e (Common.observeTy d (marked i)) o) :
    ProbeAt rowLe r e (Common.observeTy d weak) o := by
  rw [probe_eq, marked_eq, tagAt_eq] at h
  rw [probe_eq, weak_eq]
  cases o <;> simp only [MaskedProbeStep] at h ⊢ <;> first | trivial | try exact h.elim False.elim id
  case role n => exact h.elim (fun x => False.elim (c x)) id
  case variant k z => exact h.elim (fun x => c x.1.symm) id
  case arrowArgument k => exact argument_clear r d i _ c (h.elim False.elim id)

theorem forget (d r i : Nat) (D : T) (fresh : i ∉ tags D)
    (le : ProducerLeAt rowLe r (Common.observeTy d (marked i)) D) :
    ProducerLeAt rowLe r (Common.observeTy d weak) D := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  let S := tags D ++ used e o
  let j := C681.AdaptiveTags.next S
  have fj := C681.AdaptiveTags.next_fresh S
  let f := swap i j
  have df : ty f D = D :=
    C681.AdaptiveTags.swap_fixes D i j fresh (fun m => fj (List.mem_append_left _ m))
  have sf : ty f (Common.observeTy d weak) = Common.observeTy d weak := by
    rw [weak_eq]
    cases d <;> rfl
  have H := (C681.TagEquivariance.probe f (swap_twice i j) r e D o).mpr h
  rw [df] at H
  have tagged := (producerLeAt_iff_probe _ _ _).mp le _ _ H
  have safe := renamed_cleared i j e o (fun m => fj (List.mem_append_right _ m))
  have untagged := marked_clean d r i _ _ safe tagged
  have equiv := C681.TagEquivariance.probe f (swap_twice i j) r e (Common.observeTy d weak) o
  rw [sf] at equiv
  exact equiv.mp untagged

end Yulang.I143.C685.FreshArrow
