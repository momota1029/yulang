import Yulang.I144GroundCoverageCriterionC695
import Yulang.CommonRecord

namespace Yulang.I144.C695.AlignedRecord
open Common (Ty Subtype RecordTailLe)

inductive Spine : List Nat → Type where
  | nil : Spine []
  | cons (head : Ty) (rest : Spine tags) : Spine (label::tags)

def Spine.build : Spine tags → Ty
  | .nil => Common.exactEmpty
  | @Spine.cons tags label h rest => Common.record label h rest.build

def Spine.Visible : (hidden : List Nat) → Spine tags → Spine tags → Prop
  | _, .nil, .nil => True
  | hidden,@Spine.cons tags label h rest,.cons k tail =>
    (label ∉ hidden → Subtype h k) ∧ Visible (label::hidden) rest tail

theorem finite_split (hidden : List Nat) (label : Nat) (a b r s : CommonFinite.Ty Common.Row) :
    CommonFinite.RecordTailLe Common.rowLe hidden (.record label a r) (.record label b s) ↔
      (label ∉ hidden → CommonFinite.ProducerLe Common.rowLe a b)
        ∧ CommonFinite.RecordTailLe Common.rowLe (label::hidden) r s := by
  constructor
  · intro h
    refine ⟨fun visible => ?_,?_⟩
    · apply (CommonFinite.producerLe_iff_probe _ _).mpr
      intro rank env obs ok
      have hit := h.1 rank env label visible obs
      simp only [CommonFinite.probeAt_record_field,↓reduceIte] at hit
      exact hit ok
    · constructor
      · intro rank env j visible obs ok
        have neq : j ≠ label := fun same => visible (List.mem_cons.mpr (.inl same))
        have hit := h.1 rank env j (fun listed => visible (List.mem_cons.mpr (.inr listed))) obs
        simp only [CommonFinite.probeAt_record_field,neq,↓reduceIte] at hit
        exact hit ok
      · intro rank env j visible obs nontrivial ok
        have neq : j ≠ label := fun same => visible (List.mem_cons.mpr (.inl same))
        have hit := h.2 rank env j (fun listed => visible (List.mem_cons.mpr (.inr listed))) obs nontrivial
        simp only [CommonFinite.probeAt_record_optional,neq,↓reduceIte,nontrivial,or_false] at hit
        exact hit ok
  · rintro ⟨head,rest⟩
    constructor
    · intro rank env j visible obs ok
      by_cases same : j = label
      · subst j
        simp only [CommonFinite.probeAt_record_field,↓reduceIte] at ok ⊢
        exact (CommonFinite.producerLe_iff_probe _ _).mp (head visible) rank env obs ok
      · simp only [CommonFinite.probeAt_record_field,same,↓reduceIte] at ok ⊢
        exact rest.1 rank env j (fun hit => (List.mem_cons.mp hit).elim same visible) obs ok
    · intro rank env j visible obs nontrivial ok
      by_cases same : j = label
      · subst j
        simp only [CommonFinite.probeAt_record_optional,↓reduceIte] at ok ⊢
        exact (CommonFinite.producerLe_iff_probe _ _).mp (head visible) rank env obs ok
      · simp only [CommonFinite.probeAt_record_optional,same,↓reduceIte,nontrivial,or_false] at ok ⊢
        exact rest.2 rank env j (fun hit => (List.mem_cons.mp hit).elim same visible) obs nontrivial ok

theorem split_hidden (hidden : List Nat) (label : Nat) (a b r s : Ty) :
    RecordTailLe hidden (Common.record label a r) (Common.record label b s) ↔
      (label ∉ hidden → Subtype a b) ∧ RecordTailLe (label::hidden) r s := by
  constructor
  · intro h
    have split := fun d => (finite_split hidden label _ _ _ _).mp (h d)
    exact ⟨fun visible d => (split (d+1)).1 visible,fun d => (split d).2⟩
  · rintro ⟨head,rest⟩ d
    exact (finite_split hidden label _ _ _ _).mpr
      ⟨fun visible => Common.quote_observe_le (head visible) d,rest d⟩

theorem tail_exact (a b : Spine tags) (hidden : List Nat) :
    RecordTailLe hidden a.build b.build ↔ a.Visible hidden b := by
  induction a generalizing hidden with
  | nil =>
    cases b
    exact iff_true_intro fun n => CommonFinite.recordTailLe_refl _ _
  | @cons tags label h tail ih =>
    cases b with
    | cons k rest =>
      exact (split_hidden hidden label h k tail.build rest.build).trans
        (and_congr Iff.rfl (ih rest (label::hidden)))

theorem record_exact (a b : Spine (label::tags)) :
    Subtype a.build b.build ↔ a.Visible [] b := by
  cases a with
  | cons ah atail =>
    cases b with
    | cons bh btail =>
      exact (Common.common_record_iff label ah bh atail.build btail.build).trans
        (and_congr ⟨fun pr _ => pr,fun pr => pr (by simp)⟩ (tail_exact atail btail [label]))

theorem exact_visible_fields_only (tag : Nat) (a b : Ty) :
    Subtype ((Spine.cons (label := tag) (.base .unit) (.cons (label := tag) a .nil)).build)
      ((Spine.cons (label := tag) (.base .unit) (.cons (label := tag) b .nil)).build) := by
  apply (record_exact _ _).mpr
  refine ⟨fun _ => Common.subtype_refl _,?_,trivial⟩
  intro seen
  exact (seen (List.mem_cons_self)).elim

theorem naive_tail_replacement_fails (tag : Nat) :
    Subtype (Common.record tag (.base .unit) (Common.record tag .top Common.exactEmpty))
      (Common.record tag (.base .unit) (Common.record tag .bottom Common.exactEmpty)) ∧
    ¬ Subtype (Common.record tag .top Common.exactEmpty) (Common.record tag .bottom Common.exactEmpty) :=
  ⟨(by simpa only [Spine.build] using exact_visible_fields_only tag .top .bottom),fun h =>
    C694.RepresentativeObstruction.top_not_bottom ((Common.common_record_iff _ _ _ _ _).mp h).1⟩

end Yulang.I144.C695.AlignedRecord
