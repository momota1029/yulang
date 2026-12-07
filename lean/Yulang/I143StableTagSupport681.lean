import Yulang.I143TagBundles681

/-! A finite support for every observation depth on a closed regular
block. Recursive references are not traversed by the support compiler:
it scans each stored layer once, and a depth induction handles cycles. -/
namespace Yulang.I143.C681.StableTagSupport

open Common (Row Ty)
open Rectangles (T branches product)
open AdaptiveTags (tags)
open ArgumentProjection (branchMeet)

def layerTags : CommonSyntax.Layer Row ι → List Nat
  | .variant i _ => [i]
  | .union a b | .inter a b => layerTags a ++ layerTags b
  | .record _ _ b => layerTags b
  | .recordDefault _ a _ | .mask _ a => layerTags a
  | _ => []

theorem eval_support (l : CommonSyntax.Layer Row ι) (d : Nat) (a : ι → T) (S : List Nat)
    (heads : layerTags l ⊆ S) (children : ∀ j, tags (a j) ⊆ S) :
    tags (l.evalAt d a) ⊆ S := by
  induction l with
  | union l r hl hr =>
    intro k found
    rcases List.mem_append.mp found with yes | also
    · exact hl (fun _ m => heads (List.mem_append_left _ m)) yes
    · exact hr (fun _ m => heads (List.mem_append_right _ m)) also
  | inter l r hl hr =>
    intro k found
    rcases List.mem_append.mp found with yes | also
    · exact hl (fun _ m => heads (List.mem_append_left _ m)) yes
    · exact hr (fun _ m => heads (List.mem_append_right _ m)) also
  | pair l r =>
    intro k found
    exact (List.mem_append.mp found).elim (fun m => children l m) (fun m => children r m)
  | variant label p =>
    intro k found
    rcases List.mem_cons.mp found with rfl | sub
    · exact heads List.mem_cons_self
    · exact children p sub
  | record label p rest ih =>
    intro k found
    exact (List.mem_append.mp found).elim (fun m => children p m) (fun m => ih heads m)
  | recordDefault label source fallback ih =>
    cases d with
    | zero => exact ih heads
    | succ d =>
      intro k found
      exact (List.mem_append.mp found).elim (fun m => ih heads m) (fun m => children fallback m)
  | arrow arg ri result ro =>
    intro k found
    exact (List.mem_append.mp found).elim (fun m => children arg m) (fun m => children result m)
  | mask m body ih => exact ih heads
  | base | bottom | top | emptyRecord | exactEmpty =>
    intro k found
    cases found

theorem graph_support (g : CommonSyntax.Graph Row ι) (S : List Nat)
    (every : ∀ i, layerTags (g i) ⊆ S) (depth : Nat) (i : ι) :
    tags (CommonSyntax.observe g depth i) ⊆ S := by
  induction depth generalizing i with
  | zero => intro _ h; cases h
  | succ depth ih => exact eval_support (g i) depth (CommonSyntax.observe g depth) S (every i) ih

theorem root_support (g : CommonSyntax.Graph Row ι) (S : List Nat)
    (every : ∀ i, layerTags (g i) ⊆ S) (depth : Nat) (i : ι) :
    tags ((g i).evalAt depth (CommonSyntax.observe g depth)) ⊆ S :=
  eval_support _ _ _ _ (every i) (fun j => graph_support g S every depth j)

def support (body : CommonSyntax.Graph Row (Fin n)) : List Nat :=
  (List.finRange n).flatMap fun i => layerTags (body i)

theorem layer_in_support (body : CommonSyntax.Graph Row (Fin n)) (i : Fin n) :
    layerTags (body i) ⊆ support body := by
  intro k member
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,member⟩

def ref (body : CommonSyntax.Graph Row (Fin n)) (i : Fin n) : CommonSyntax.State Row :=
  CommonSyntax.closeBlock (fun j => (body j).map Sum.inl) i

theorem ref_graph (body : CommonSyntax.Graph Row (Fin n)) (i : Fin n) :
    (body i).map (ref body) = CommonSyntax.graph Row (ref body i) := by
  unfold ref
  rw [CommonSyntax.graph_closeBlock,CommonSyntax.Layer.map_comp]
  rfl

/-- The body has internal references only; external atoms are supplied
as literal layers, not as unbounded additional graph states. -/
def close (body : CommonSyntax.Graph Row (Fin n)) (root : Fin n) : Ty :=
  (body root).map (ref body)

theorem close_observe (body : CommonSyntax.Graph Row (Fin n)) (root : Fin n) (depth : Nat) :
    Common.observeTy depth (close body root) = (body root).evalAt depth (CommonSyntax.observe body depth) :=
  CommonSyntax.eval_morphism body (CommonSyntax.graph Row) (ref body) (ref_graph body) depth (body root)

def supported (U : Ty) (S : List Nat) : Prop :=
  ∀ depth, tags (Common.observeTy depth U) ⊆ S

theorem close_supported (body : CommonSyntax.Graph Row (Fin n)) (root : Fin n) :
    supported (close body root) (support body) := by
  intro depth
  rw [close_observe]
  exact root_support body _ (layer_in_support body) depth root

theorem branch_support (t : T) :
    ∀ C ∈ branches t, ∀ d ∈ C, tags d ⊆ tags t := by
  induction t with
  | bottom =>
    intro C selected d inside
    have empty : C = [] := List.mem_singleton.mp selected
    subst C
    cases inside
  | arrow a ri b ro =>
    intro C selected d inside
    have singleton : C = [a] := List.mem_singleton.mp selected
    subst C
    obtain rfl := List.mem_singleton.mp inside
    exact fun k member => List.mem_append_left _ member
  | union l r il ir =>
    intro C selected d inside
    obtain ⟨left,lm,h⟩ := List.mem_flatMap.mp selected
    obtain ⟨right,rm,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp inside with lm2 | rm2
    · exact fun k m => List.mem_append_left _ (il left lm d lm2 m)
    · exact fun k m => List.mem_append_right _ (ir right rm d rm2 m)
  | inter l r il ir =>
    intro C selected d inside
    rcases List.mem_append.mp selected with left | right
    · exact fun k m => List.mem_append_left _ (il C left d inside m)
    · exact fun k m => List.mem_append_right _ (ir C right d inside m)
  | mask m t ih => exact ih
  | base | top | pair | emptyRecord | exactEmpty | record | recordDefault | variant =>
    intro _ mem
    cases mem

theorem meet_support (C : List T) (S : List Nat) (supports : ∀ D ∈ C, tags D ⊆ S) :
    tags (branchMeet C) ⊆ S := by
  induction C with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro i m
    rcases List.mem_append.mp m with left | right
    · exact supports a List.mem_cons_self left
    · exact ih (fun d dm => supports d (List.mem_cons_of_mem _ dm)) right

theorem guarded_support (U : Ty) (S : List Nat) (uniform : supported U S) (depth : Nat) :
    ∀ C ∈ branches (Common.observeTy depth U), tags (branchMeet C) ⊆ S := by
  intro C found
  exact meet_support C S (fun D dm _ m => uniform depth (branch_support _ C found D dm m))

end Yulang.I143.C681.StableTagSupport
