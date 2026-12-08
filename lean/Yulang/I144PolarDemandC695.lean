import Yulang.I144ReifyAlignedTargetC695

namespace Yulang.I144.C695.StructuralTarget

def neutral (p : Bool) : Common.Ty := if p then .top else .bottom

def conjunct (p : Bool) (a b : Common.Ty) : Common.Ty := if p then .inter a b else .union a b

theorem rel_neutral (p : Bool) (a : Common.Ty) : Rel p a (neutral p) := by
  cases p
  · exact CommonEffectTypeNormalisation.bottom_subtype _
  · exact CommonEffectTypeNormalisation.subtype_top _

theorem rel_conjunct (p : Bool) (x a b : Common.Ty) :
    Rel p x (conjunct p a b) ↔ Rel p x a ∧ Rel p x b := by
  cases p
  · exact Common.common_union_is_join _ _ _
  · exact Common.common_inter_is_meet _ _ _

inductive Demand {α : Type} : {p : Bool} → Tree α p → Type where
  | any : Demand t
  | both (a b : Demand t) : Demand t
  | leaf (target : Common.Ty) : Demand (Tree.leaf axis)
  | pair (first : Demand a) (last : Demand b) : Demand (Tree.pair a b)
  | variant (tag : Nat) (body : Demand a) : Demand (Tree.variant tag a)
  | arrow (arg : Demand a) (ret : Demand b) (r s : Common.Row) : Demand (Tree.arrow a b r s)

def Demand.denote : {p : Bool} → {t : Tree α p} → Demand t → Common.Ty
  | p,_,.any => neutral p
  | p,_,.both a b => conjunct p a.denote b.denote
  | _,_,.leaf k => k
  | _,_,.pair a b => Common.pair a.denote b.denote
  | _,_,.variant tag a => Common.variant tag a.denote
  | _,_,.arrow a b r s => Common.arrow a.denote r b.denote s

theorem Demand.samples_to_envelope {t : Tree α p} (d : Demand t)
    (samples : ∀ x ∈ t.samples, Rel p (t.read x) d.denote) :
    Rel p t.envelope d.denote := by
  induction d with
  | any => exact rel_neutral _ _
  | both a b ha hb =>
    exact (rel_conjunct _ _ _ _).mpr
      ⟨ha fun x hit => ((rel_conjunct _ _ _ _).mp (samples x hit)).1,
       hb fun x hit => ((rel_conjunct _ _ _ _).mp (samples x hit)).2⟩
  | leaf t => exact samples _ (List.mem_singleton_self _)
  | pair a b ha hb =>
    exact (rel_pair _ _ _ _ _).mpr
      ⟨ha fun x hit => ((rel_pair _ _ _ _ _).mp (samples x (List.mem_append_left _ hit))).1,
       hb fun x hit => ((rel_pair _ _ _ _ _).mp (samples x (List.mem_append_right _ hit))).2⟩
  | variant tag a h =>
    exact (rel_variant _ _ _ _).mpr (h fun x hit => (rel_variant _ _ _ _).mp (samples x hit))
  | arrow a b r s ha hb =>
    exact (rel_arrow _ _ _ _ _ _ _).mpr
      ⟨ha fun x hit => ((rel_arrow _ _ _ _ _ _ _).mp (samples x (List.mem_append_left _ hit))).1,
       hb fun x hit => ((rel_arrow _ _ _ _ _ _ _).mp (samples x (List.mem_append_right _ hit))).2⟩

theorem Demand.exact_samples {t : Tree α p} (d : Demand t) :
    (∀ x ∈ t.samples, Rel p (t.read x) d.denote) ↔
      ∀ x, Rel p (t.read x) d.denote :=
  ⟨fun h x => rel_trans (t.read_below_envelope x) (d.samples_to_envelope h),
   fun h x _ => h x⟩

theorem Demand.exact_envelope {t : Tree α p} (d : Demand t) :
    Rel p t.envelope d.denote ↔ ∀ x, Rel p (t.read x) d.denote :=
  ⟨fun h x => rel_trans (t.read_below_envelope x) h,
   fun h => d.samples_to_envelope fun x _ => h x⟩

end Yulang.I144.C695.StructuralTarget
