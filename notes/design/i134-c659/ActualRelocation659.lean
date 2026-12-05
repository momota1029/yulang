import Relocation659
import NegativeFinal

open C659 C657
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C659Actual

private def swap659 (a b x : FileSite) : FileSite :=
  if x = a then b else if x = b then a else x

private theorem swap_twice659 (a b x : FileSite) : swap659 a b (swap659 a b x) = x := by
  by_cases ab : a = b
  · subst b
    by_cases xa : x = a <;> simp [swap659,xa]
  · have ba := Ne.symm ab
    by_cases xa : x = a
    · subst x
      simp [swap659,ba]
    · by_cases xb : x = b
      · subst x
        simp [swap659,ba]
      · simp [swap659,xa,xb]

private def firstHead : FileSite := ⟨"h.yu",0,0,28⟩
private def secondHead : FileSite := ⟨"h.yu",1,49,77⟩
private def firstBinder : FileSite := ⟨"h.yu",0,24,26⟩
private def secondBinder : FileSite := ⟨"h.yu",1,73,75⟩
private def headSwap := swap659 firstHead secondHead
private def binderSwap := swap659 firstBinder secondBinder
def moveBoth659 := binderSwap ∘ headSwap
def undoBoth659 := headSwap ∘ binderSwap

theorem move_both_inverse659 :
    Function.LeftInverse undoBoth659 moveBoth659 ∧ Function.LeftInverse moveBoth659 undoBoth659 := by
  constructor <;> intro s <;>
    simp only [moveBoth659,undoBoth659,Function.comp_apply,headSwap,binderSwap,swap_twice659]

theorem original_ambiguous_relocation659 :
    RowRelocation659 (inp .ourPub) (inp .pubOur) moveBoth659 := by
  constructor
  · cbv
  · cbv
  · cbv
  · rfl
  · intro sites
    have left : (inp .ourPub).loaded.map (movedHeadSites659 moveBoth659) =
        [(secondHead,secondBinder),(firstHead,firstBinder)] := by cbv
    have right : (inp .pubOur).loaded.map headSites659 =
        [(firstHead,firstBinder),(secondHead,secondBinder)] := by cbv
    rw [left,right]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact or_comm

/-- Two genuinely reauthored child orders recover the same interpreted
model family after transporting the physical keys of the *same* written
heads. Checks for the two original graphs remain separate. -/
theorem original_ambiguity_graphs_are_isomorphic659 :
    ∃ g h, GraphWritten (files .ourPub) C656OrdinaryData.q g ∧
      GraphWritten (files .pubOur) C656OrdinaryData.q h ∧
      (∀ v, ((v ∘ rekey659 moveBoth659) (.seed (inp .ourPub).argument.callbackSite) =
          (inp .ourPub).argument.body.seed ∧ GlobalModel g.flows (v ∘ rekey659 moveBoth659)) ↔
        (v (.seed (inp .pubOur).argument.callbackSite) =
          (inp .pubOur).argument.body.seed ∧ GlobalModel h.flows v)) := by
  have a := (source_ingress_exact _ _ _).mp (exact_guarded .ourPub)
  have b := (source_ingress_exact _ _ _).mp (exact_guarded .pubOur)
  have g := (make_graph_exact659 _ _ _).mp
    (show runGraph (files .ourPub) C656OrdinaryData.q = some (makeGraph (inp .ourPub)) by
      simp [runGraph,exact_guarded])
  have h := (make_graph_exact659 _ _ _).mp
    (show runGraph (files .pubOur) C656OrdinaryData.q = some (makeGraph (inp .pubOur)) by
      simp [runGraph,exact_guarded])
  exact ⟨_,_,g,h,checked_graph_models_relocate659 a b g h original_ambiguous_relocation659⟩

#print axioms move_both_inverse659
#print axioms original_ambiguous_relocation659
#print axioms original_ambiguity_graphs_are_isomorphic659
end C659Actual
