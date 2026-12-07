import Yulang.I143ArrowJoin679
import Yulang.CommonDefault

/-! Join-preserving constructors combine leaf maxima without changing
which source assignment is evaluated at each test. Term-level unions
are distinct from live formula disjunctions. -/
namespace Yulang.I143.C679.JoinTrees
open Common (Ty Subtype Equivalent)
open CommonFinite
open Yulang.I143.C678.PairTreeExtrema (imageJoin imageJoin_le)

universe u
variable {ι : Type u}

structure Unary where
  run : Ty → Ty
  mono : ∀ {a b}, Subtype a b → Subtype (run a) (run b)
  group : ∀ a b, Equivalent (.union (run a) (run b)) (run (.union a b))

structure Binary where
  run : Ty → Ty → Ty
  mono : ∀ {a b c d}, Subtype a c → Subtype b d → Subtype (run a b) (run c d)
  group : ∀ a b c d, Equivalent (.union (run a b) (run c d)) (run (.union a c) (.union b d))

def Unary.required (l : Nat) : Unary :=
  ⟨Common.required l, fun h => Common.common_record_mono l h (Common.subtype_refl _),
    CommonCanonicalShapes.required_union_group l⟩

def Unary.variant (l : Nat) : Unary :=
  ⟨Common.variant l, fun h => (Common.common_variant_iff l _ _).mpr h,
    CommonCanonicalShapes.variant_union_group l⟩

def Binary.pair : Binary :=
  ⟨Common.pair, fun h k => (Common.common_pair_iff _ _ _ _).mpr ⟨h,k⟩,
    CommonCanonicalShapes.pair_union_group⟩

theorem record_union_group (l : Nat) (a b c d : Ty) :
    Equivalent (.union (Common.record l a b) (Common.record l c d))
      (Common.record l (.union a c) (.union b d)) := by
  apply (CommonCanonicalShapes.equivalent_iff_probes _ _).mpr
  intro depth rank env obs
  cases depth <;> cases rank <;> cases obs <;>
    simp [Common.record, Common.observeTy, CommonSyntax.Layer.evalAt,
      CommonSyntax.observe, CommonSyntax.graph, ProbeAt,
      ProbeStep, MaskedProbeStep]
  all_goals split <;> try simp
  all_goals exact and_or_right.symm

def Binary.record (l : Nat) : Binary :=
  ⟨Common.record l, Common.common_record_mono l, record_union_group l⟩

/-- Only the *known absent* source is admitted. The analogous binary
operation on arbitrary sources and fallbacks does not preserve joins. -/
def Unary.defaultEmpty (l : Nat) : Unary where
  run x := Common.recordDefault l Common.exactEmpty x
  mono h := Common.common_default_mono l (Common.subtype_refl _) h
  group a b := by
    let e := Common.exactEmpty
    have ea := Common.default_exactEmpty l a
    have eb := Common.default_exactEmpty l b
    have merge : Equivalent (.union e e) e :=
      ⟨(CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_refl _,Common.subtype_refl _⟩,
        ((CommonEffectUniversalArms.union_le_iff _ _ _).mp (Common.subtype_refl (.union e e))).1⟩
    have first :
        Equivalent (.union (Common.recordDefault l e a) (Common.recordDefault l e b))
          (.union (Common.record l a e) (Common.record l b e)) :=
      ⟨Common.common_union_mono ea.1 eb.1,Common.common_union_mono ea.2 eb.2⟩
    have grouped :
        Equivalent (.union (Common.record l a e) (Common.record l b e))
          (Common.record l (.union a b) (.union e e)) :=
      record_union_group l a e b e
    have last :
        Equivalent (Common.record l (.union a b) (.union e e)) (Common.record l (.union a b) e) :=
      ⟨Common.common_record_mono l (Common.subtype_refl _) merge.1,
        Common.common_record_mono l (Common.subtype_refl _) merge.2⟩
    exact Common.equivalent_trans first (Common.equivalent_trans grouped
      (Common.equivalent_trans last (Common.equivalent_symm (Common.default_exactEmpty l (.union a b)))))

private theorem union_exchange (a b c d : Ty) :
    Equivalent (.union (.union a b) (.union c d)) (.union (.union a c) (.union b d)) := by
  simp only [Equivalent, CommonEffectUniversalArms.union_le_iff]
  have h (w x y z : Ty) :
      Subtype w (.union (.union w x) (.union y z)) ∧
      Subtype x (.union (.union w x) (.union y z)) ∧
      Subtype y (.union (.union w x) (.union y z)) ∧
      Subtype z (.union (.union w x) (.union y z)) := by
    simpa only [CommonEffectUniversalArms.union_le_iff, and_assoc] using
      (Common.subtype_refl (.union (.union w x) (.union y z)))
  exact ⟨⟨⟨(h a c b d).1,(h a c b d).2.2.1⟩,(h a c b d).2.1,(h a c b d).2.2.2⟩,
    ⟨⟨(h a b c d).1,(h a b c d).2.2.1⟩,(h a b c d).2.1,(h a b c d).2.2.2⟩⟩

def Binary.union : Binary := ⟨.union, Common.common_union_mono, union_exchange⟩

theorem Unary.join (h : Unary) (f : ι → Ty) (first : ι) (more : List ι) :
    Equivalent (imageJoin (fun i => h.run (f i)) first more)
      (h.run (imageJoin f first more)) := by
  induction more generalizing first with
  | nil => exact Common.equivalent_refl _
  | cons i more ih =>
    have e := ih i
    have q := h.group (f first) (imageJoin f i more)
    exact ⟨Common.subtype_trans (Common.common_union_mono (Common.subtype_refl _) e.1) q.1,
      Common.subtype_trans q.2 (Common.common_union_mono (Common.subtype_refl _) e.2)⟩

theorem Binary.join (h : Binary) (f g : ι → Ty) (first : ι) (more : List ι) :
    Equivalent (imageJoin (fun i => h.run (f i) (g i)) first more)
      (h.run (imageJoin f first more) (imageJoin g first more)) := by
  induction more generalizing first with
  | nil => exact Common.equivalent_refl _
  | cons i more ih =>
    have e := ih i
    have q := h.group (f first) (g first) (imageJoin f i more) (imageJoin g i more)
    exact ⟨Common.subtype_trans (Common.common_union_mono (Common.subtype_refl _) e.1) q.1,
      Common.subtype_trans q.2 (Common.common_union_mono (Common.subtype_refl _) e.2)⟩

inductive Tree (ι : Type u) where
  | leaf (f : ι → Ty) (w : ι) (largest : ∀ i, Subtype (f i) (f w))
  | unary (h : Unary) (child : Tree ι)
  | binary (h : Binary) (left right : Tree ι)
  | arrow (dom : ι → Ty) (minimum : Ty)
      (tests : List ι) (lower : ∀ i, Subtype minimum (dom i))
      (greatest : ∀ a, (∀ i ∈ tests, Subtype a (dom i)) → Subtype a minimum)
      (incoming outgoing : Common.Row) (result : Tree ι)

namespace Tree
def eval : Tree ι → ι → Ty
  | .leaf f _ _, i => f i
  | .unary h x, i => h.run (x.eval i)
  | .binary h l r, i => h.run (l.eval i) (r.eval i)
  | .arrow dom _ _ _ _ ri ro res, i => Common.arrow (dom i) ri (res.eval i) ro

def maximum : Tree ι → Ty
  | .leaf f w _ => f w
  | .unary h x => h.run x.maximum
  | .binary h l r => h.run l.maximum r.maximum
  | .arrow _ min _ _ _ ri ro res => Common.arrow min ri res.maximum ro

def indices : Tree ι → List ι
  | .leaf _ w _ => [w]
  | .unary _ x => x.indices
  | .binary _ l r => l.indices ++ r.indices
  | .arrow _ _ ws _ _ _ _ res => ws ++ res.indices

theorem indices_nonempty (t : Tree ι) : t.indices ≠ [] := by
  induction t with
  | leaf => simp [indices]
  | unary _ _ ih => exact ih
  | binary _ _ _ ih _ => simp [indices,ih]
  | arrow _ _ _ _ _ _ _ _ ih => simp [indices,ih]

theorem pointwise (t : Tree ι) (i : ι) : Subtype (t.eval i) t.maximum := by
  induction t with
  | leaf _ _ largest => exact largest i
  | unary h _ ih => exact h.mono ih
  | binary h _ _ hl hr => exact h.mono hl hr
  | arrow _ _ _ lower _ ri ro _ ih => exact ArrowJoin.arrow_mono ri ro (lower i) ih

theorem glued (t : Tree ι) (first : ι) (more : List ι)
    (cover : t.indices ⊆ first :: more) :
    Equivalent (imageJoin t.eval first more) t.maximum := by
  induction t with
  | leaf f w largest =>
    exact ⟨(imageJoin_le f first more (f w)).mpr (fun i _ => largest i),
      (imageJoin_le f first more (imageJoin f first more)).mp (Common.subtype_refl _)
        w (cover (by simp [indices]))⟩
  | unary h x ih =>
    have e := ih cover
    have q := h.join x.eval first more
    exact ⟨Common.subtype_trans q.1 (h.mono e.1),Common.subtype_trans (h.mono e.2) q.2⟩
  | binary h l r hl hr =>
    have a := hl (fun i hi => cover (List.mem_append_left _ hi))
    have b := hr (fun i hi => cover (List.mem_append_right _ hi))
    have q := h.join l.eval r.eval first more
    exact ⟨Common.subtype_trans q.1 (h.mono a.1 b.1),Common.subtype_trans (h.mono a.2 b.2) q.2⟩
  | arrow dom min ws lower greatest ri ro res ih =>
    have wd : ws ⊆ first :: more := fun i hi => cover (List.mem_append_left _ hi)
    have captures : res.indices ⊆ first :: more := fun i hi => cover (List.mem_append_right _ hi)
    have d : Equivalent (ArrowJoin.meet dom first more) min :=
      ⟨greatest _ (fun i hi =>
          (ArrowJoin.le_meet _ _ _ _).mp (Common.subtype_refl _) i (wd hi)),
        (ArrowJoin.le_meet _ _ _ _).mpr (fun i _ => lower i)⟩
    have r := ih captures
    have q := ArrowJoin.join dom res.eval ri ro first more
    exact ⟨Common.subtype_trans q.1 (ArrowJoin.arrow_mono ri ro d.2 r.1),
      Common.subtype_trans (ArrowJoin.arrow_mono ri ro d.1 r.2) q.2⟩

theorem finite_tests (t : Tree ι) (out : Ty) :
    (∀ i ∈ t.indices, Subtype (t.eval i) out) ↔ Subtype t.maximum out := by
  cases hi : t.indices with
  | nil => exact False.elim (t.indices_nonempty hi)
  | cons first more =>
    have e := t.glued first more (by rw [hi]; exact fun _ h => h)
    exact (imageJoin_le _ _ _ _).symm.trans
      ⟨fun h => Common.subtype_trans e.2 h,fun h => Common.subtype_trans e.1 h⟩

theorem universal (t : Tree ι) (out : Ty) :
    (∀ i, Subtype (t.eval i) out) ↔ Subtype t.maximum out :=
  ⟨fun h => (t.finite_tests out).mp (fun i _ => h i),fun h i => Common.subtype_trans (t.pointwise i) h⟩

end Tree
end Yulang.I143.C679.JoinTrees
