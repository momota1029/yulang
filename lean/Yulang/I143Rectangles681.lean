import Yulang.I143DiagonalObservation680

/-! Exact finite rectangles for the fixed-level argument observation of
an arbitrary finite concrete approximation. The queried arrow's input
and output are independent *within one branch*, not across branches. -/
namespace Yulang.I143.C681.Rectangles

open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt ProducerLe
  producerLeAt_iff_probe producerLe_iff_probe)
open C680.DiagonalObservation (cross_at)

abbrev T := CommonFinite.Ty Row

private theorem top_weakens (a : T) : ProducerLe rowLe a .top := by
  apply (producerLe_iff_probe _ _).mpr
  intro rank e o demand
  cases rank <;> cases o <;> first | exact CommonFinite.probeAt_trivial _ _ | contradiction

private theorem bottom_weakens (b : T) : ProducerLe rowLe .bottom b :=
  (producerLe_iff_probe _ _).mpr (fun rk _ o _ => CommonFinite.probeAt_bottom rk o)

theorem split_arrow (rank : Nat) (input output target : T) (ri ro : Row) :
    ProducerLeAt rowLe rank (.arrow input ri output ro) target ↔
      ProducerLeAt rowLe rank (.arrow input ri .bottom ro) target ∧
        ProducerLeAt rowLe rank (.arrow .top ri output ro) target := by
  constructor
  · intro actual
    have low : ProducerLe rowLe (.arrow input ri .bottom ro) (.arrow input ri output ro) :=
      CommonFinite.producerLe_arrow (leRow := rowLe) Common.rowLe_trans
        (CommonFinite.producerLe_refl (leRow := rowLe) _) (Common.rowLe_refl _) (bottom_weakens _) (Common.rowLe_refl _)
    have high : ProducerLe rowLe (.arrow .top ri output ro) (.arrow input ri output ro) :=
      CommonFinite.producerLe_arrow (leRow := rowLe) Common.rowLe_trans
        (top_weakens _) (Common.rowLe_refl _) (CommonFinite.producerLe_refl (leRow := rowLe) _) (Common.rowLe_refl _)
    constructor <;> apply (producerLeAt_iff_probe rank _ _).mpr
    · intro e o demand
      exact (producerLe_iff_probe _ _).mp low rank e o ((producerLeAt_iff_probe rank _ _).mp actual e o demand)
    · intro e o demand
      exact (producerLe_iff_probe _ _).mp high rank e o ((producerLeAt_iff_probe rank _ _).mp actual e o demand)
  · rintro ⟨first,last⟩
    exact cross_at rank input .bottom .top output target ri ro first last

def product (a b : List (List T)) : List (List T) :=
  a.flatMap fun l => b.map fun r => l ++ r

def branches : T → List (List T)
  | .bottom => [[]]
  | .arrow a _ _ _ => [[a]]
  | .union l r => product (branches l) (branches r)
  | .inter l r => branches l ++ branches r
  | .mask _ t => branches t
  | _ => []

def branchHolds (rank : Nat) (argument : T) (C : List T) : Prop :=
  ∀ d ∈ C, ProducerLeAt rowLe rank argument d

def accepts (rank : Nat) (argument : T) (ts : List (List T)) : Prop :=
  ∃ C ∈ ts, branchHolds rank argument C

private theorem accepts_product (rank : Nat) (x : T) (a b : List (List T)) :
    accepts rank x (product a b) ↔ accepts rank x a ∧ accepts rank x b := by
  constructor
  · rintro ⟨C,inProd,proof⟩
    obtain ⟨l,lm,h⟩ := List.mem_flatMap.mp inProd
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp h
    subst C
    exact ⟨⟨l,lm,fun d h => proof d (List.mem_append_left _ h)⟩,
      ⟨r,rm,fun d h => proof d (List.mem_append_right _ h)⟩⟩
  · rintro ⟨⟨l,lm,yes⟩,⟨r,rm,also⟩⟩
    exact ⟨l++r,List.mem_flatMap.mpr ⟨l,lm,List.mem_map.mpr ⟨r,rm,rfl⟩⟩,
      fun d h => (List.mem_append.mp h).elim (yes d) (also d)⟩

private theorem accepts_append (rank : Nat) (x : T) (a b : List (List T)) :
    accepts rank x (a++b) ↔ accepts rank x a ∨ accepts rank x b := by
  constructor
  · rintro ⟨C,found,h⟩
    exact (List.mem_append.mp found).elim (fun m => Or.inl ⟨C,m,h⟩) (fun m => Or.inr ⟨C,m,h⟩)
  · rintro (⟨C,m,h⟩ | ⟨C,m,h⟩)
    · exact ⟨C,List.mem_append_left _ m,h⟩
    · exact ⟨C,List.mem_append_right _ m,h⟩

theorem probe_exact_mask (t : T) (rank : Nat) (e : CommonFinite.Environment Row)
    (key : Nat) (mask : List Nat) :
    MaskedProbeStep rowLe e
      (fun x y => ∀ ctx obs, ProbeAt rowLe rank ctx y obs → ProbeAt rowLe rank ctx x obs)
      mask t (.arrowArgument key) ↔
      accepts rank (e.types key) (branches t) := by
  induction t generalizing mask <;> try simp [MaskedProbeStep,branches,accepts,branchHolds]
  case union l r il ir =>
    exact (and_congr (il mask) (ir mask)).trans (accepts_product _ _ _ _).symm
  case inter l r il ir =>
    simpa only [accepts,branchHolds,List.mem_append] using
      (or_congr (il mask) (ir mask)).trans (accepts_append _ _ _ _).symm
  case arrow a ri b ro =>
    exact (producerLeAt_iff_probe rank _ _).symm
  case mask extra inner ih => exact ih (mask ++ extra)

theorem probe_exact (t : T) (rank : Nat) (e : CommonFinite.Environment Row) (key : Nat) :
    ProbeAt rowLe (rank+1) e t (.arrowArgument key) ↔ accepts rank (e.types key) (branches t) :=
  probe_exact_mask t rank e key []

theorem rectangles (t : T) (rank : Nat) (ri ro : Row) (input output : T) :
    accepts rank (.arrow input ri output ro) (branches t) ↔
      ∃ C ∈ branches t, branchHolds rank (.arrow input ri .bottom ro) C ∧
        branchHolds rank (.arrow .top ri output ro) C := by
  constructor
  · rintro ⟨C,found,good⟩
    exact ⟨C,found,fun d dm => ((split_arrow rank input output d ri ro).mp (good d dm)).1,
      fun d dm => ((split_arrow rank input output d ri ro).mp (good d dm)).2⟩
  · rintro ⟨C,found,l,r⟩
    exact ⟨C,found,fun d dm => (split_arrow rank input output d ri ro).mpr ⟨l d dm,r d dm⟩⟩

end Yulang.I143.C681.Rectangles
