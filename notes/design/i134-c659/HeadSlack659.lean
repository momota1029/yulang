import LeastRows659
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Models653

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

def raiseOne (h : HeadRead) (base : RowSet) (f : String) (k : HeadRead) : RowSet :=
  if k = h then (fun x => base x ∨ x = f) else base

def independentHead (p : InputRead) (h : HeadRead) : Prop :=
  ∀ k ∈ p.loaded, k ≠ h →
    k.headerSite ≠ h.headerSite ∧ k.binderSite ≠ h.binderSite

theorem single_raised_head_fits659 (p : InputRead) (h : HeadRead)
    (r : RowSet) (f : String) (seed : subRow p.argument.body.seed r)
    (independent : independentHead p h) :
    FitsOriginalRows p r (raiseOne h r f) := by
  refine ⟨seed,?_,?_⟩
  · intro j _ effect q
    by_cases choose : j = h
    · rw [raiseOne,ite_eq_left choose]
      exact Or.inl q
    · rw [raiseOne,ite_eq_right choose]
      exact q
  · intro j jm k km aliases
    by_cases left : j = h
    · subst j
      have right : k = h := by
        by_cases same : k = h
        · exact same
        · have d := independent k km same
          rcases aliases with a|b
          · exact False.elim (d.1 a.symm)
          · exact False.elim (d.2 b.symm)
      subst k
      rfl
    · by_cases right : k = h
      · subst k
        have d := independent j jm left
        rcases aliases with a|b
        · exact False.elim (d.1 a)
        · exact False.elim (d.2 b)
      · simp [raiseOne,left,right]

/-- Holding the actual argument fixed, a physically independent
candidate can acquire a fresh effect at both its head and written
binder without forcing that effect into the argument or another
candidate. The witness is a source/graph model, not a selection. -/
theorem checked_graph_has_independent_strict_head659 {files : List OriginalFile}
    {q : OriginalOccurrence} {g : SharedGraph} (checked : checkGraph files q g = true) :
    ∃ p, SourceIngress files q p ∧
      ∀ h ∈ p.loaded, ∀ r : RowSet, ∀ f : String,
        subRow p.argument.body.seed r → ¬ r f → independentHead p h →
        ∃ v : GlobalRows,
          v (.seed p.argument.callbackSite) = p.argument.body.seed ∧
          GlobalModel g.flows v ∧ v (.argument p.argument.argumentSite) = r ∧
          v (.head h.headerSite) f ∧ v (.binder h.binderSite) f ∧
          ¬ subRow (v (.head h.headerSite)) (v (.argument p.argument.argumentSite)) ∧
          ∀ k ∈ p.loaded, k ≠ h →
            v (.head k.headerSite) = r ∧ v (.binder k.binderSite) = r := by
  obtain ⟨p,source,_,flows⟩ := written_graph_preserves_order659
    ((checked_graph_exact659 _ _ _).mp checked)
  refine ⟨p,source,?_⟩
  intro h hm r f seed absent independent
  have fit := single_raised_head_fits659 p h r f seed independent
  obtain ⟨v,base,model,actual,heads⟩ := (row_family_exact_graph _ _ _).mp fit
  have high : v (.head h.headerSite) f := by rw [(heads h hm).1]; simp [raiseOne]
  have highBinder : v (.binder h.binderSite) f := by rw [(heads h hm).2]; simp [raiseOne]
  have notReverse : ¬ subRow (v (.head h.headerSite)) (v (.argument p.argument.argumentSite)) := by
    intro e
    exact absent (actual ▸ e f high)
  refine ⟨v,base,flows.symm ▸ model,actual,high,highBinder,notReverse,?_⟩
  intro k km distinct
  simpa only [raiseOne,ite_eq_right distinct] using heads k km

#print axioms single_raised_head_fits659
#print axioms checked_graph_has_independent_strict_head659
end C659
