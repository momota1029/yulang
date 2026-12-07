import Yulang.I143OrderedArrowMeet680

/-! Fixed finite sampling has a sharp binder-identity boundary for this
shape. Repeating the inner parameter forces the fresh-tag obstruction
even if the third (outer-result) parameter is a different binder. -/
namespace Yulang.I143.C680.AxisDichotomy
open Yulang.I143.C679
open Common (Ty Subtype Row arrow)
open NoFiniteProbes (edge inner onlyTag fresh_tag inner_rank_forces_tag tagged)
open CommonFinite (ProbeAt ProbeStep)
open OrderedArrowMeet (atAxes)
open Yulang.I143.C678.PairTreeExtrema (imageJoin imageJoin_le)

variable {n : Nat}
abbrev Valuation (n : Nat) := Fin n → Ty
def domain (i k : Fin n) (ls : Valuation n) : Ty := edge (inner (ls i)) (ls k)

private def env (t : CommonFinite.Ty Row) : CommonFinite.Environment Row :=
  ⟨fun _ => t,fun _ => []⟩

private theorem meet_probe {ι : Type} (f : ι → Ty) (first : ι) (more : List ι)
    (depth rank : Nat) (e : CommonFinite.Environment Row) (obs : CommonFinite.Observation Row) :
    ProbeAt Common.rowLe rank e (Common.observeTy depth (ArrowJoin.meet f first more)) obs ↔
      ∃ j ∈ first :: more, ProbeAt Common.rowLe rank e (Common.observeTy depth (f j)) obs := by
  induction more generalizing first with
  | nil => simp [ArrowJoin.meet]
  | cons j more ih =>
    have h : ProbeAt Common.rowLe rank e
        (Common.observeTy depth (.inter (f first) (ArrowJoin.meet f j more))) obs ↔
      ProbeAt Common.rowLe rank e (Common.observeTy depth (f first)) obs ∨
      ProbeAt Common.rowLe rank e (Common.observeTy depth (ArrowJoin.meet f j more)) obs := by
      cases rank <;> cases obs <;> simp [Common.observeTy,CommonSyntax.Layer.evalAt,ProbeAt,ProbeStep]
    exact h.trans ((or_congr Iff.rfl (ih j)).trans (by simp only [List.mem_cons,or_and_right,
      exists_or,exists_eq_left]))

theorem not_common_domain (i k : Fin n) (first : Valuation n) (more : List (Valuation n))
    (l : Nat) (novel : ∀ ls ∈ first :: more, ¬ onlyTag (ls i) l) :
    ¬ Subtype (ArrowJoin.meet (domain i k) first more) (domain i k (fun _ => tagged l)) := by
  intro h
  let e := env (Common.observeTy 2 (inner (tagged l)))
  have target : ProbeAt Common.rowLe 2 e
      (Common.observeTy 3 (domain i k (fun _ => tagged l))) (.arrowArgument 0) := by
    change ∀ a obs, ProbeAt Common.rowLe 1 a (Common.observeTy 2 (inner (tagged l))) obs →
      ProbeAt Common.rowLe 1 a (Common.observeTy 2 (inner (tagged l))) obs
    exact fun _ _ p => p
  have observed := (CommonFinite.producerLe_iff_probe _ _).mp (h 3) 2 e _ target
  obtain ⟨ls,member,seen⟩ := (meet_probe (domain i k) first more 3 2 e (.arrowArgument 0)).mp observed
  exact novel ls member (inner_rank_forces_tag (ls i) l seen)

/-- Precise quantifier order: each fixed nonempty sample list fails for
*some* bound. The counterexample valuation may put a fresh tag at
every binder; the sampled valuations need not agree at any binder. -/
theorem repeating_no_finite_tests (i k : Fin n) (ri ro : Row) (r : Ty)
    (first : Valuation n) (more : List (Valuation n)) :
    ∃ upper, (∀ ls ∈ first :: more, Subtype (atAxes i i k ri ro r ls) upper) ∧
      ∃ ls, ¬ Subtype (atAxes i i k ri ro r ls) upper := by
  let f := atAxes i i k ri ro r
  let upper := imageJoin f first more
  obtain ⟨l,_,fresh⟩ := fresh_tag ((first :: more).map (fun ls => ls i)) 0
  refine ⟨upper,(imageJoin_le f first more upper).mp (Common.subtype_refl _),
    fun _ => tagged l,?_⟩
  intro h
  have grouped := ArrowJoin.join (domain i k) (fun _ => r) ri ro first more
  have bad := Common.subtype_trans h grouped.1
  have firstProof : ∀ ls ∈ first :: more, ¬ onlyTag (ls i) l :=
    fun ls member => fresh _ (List.mem_map.mpr ⟨ls,member,rfl⟩)
  exact not_common_domain i k first more l firstProof
    ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp bad).1

end Yulang.I143.C680.AxisDichotomy
