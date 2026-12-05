import SharedGraph659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

def seedKey (p : InputRead) : RowKey := .seed p.argument.callbackSite
def sourceKey (p : InputRead) : RowKey := .copiedSource p.argument.constructorSite
def argumentKey (p : InputRead) : RowKey := .argument p.argument.argumentSite

def rosterKeys (p : InputRead) : List RowKey :=
  [seedKey p,sourceKey p,argumentKey p] ++
    p.loaded.flatMap (fun h => [RowKey.head h.headerSite,RowKey.binder h.binderSite])

/-- All vertices not named by the source can be given the empty row.
The authored effect seed is fixed; the least extension of a *specified*
actual row assigns that row to every other named vertex. This does not
select a candidate or use an implementation to choose the actual row. -/
def leastExtension (p : InputRead) (actual : RowSet) (k : RowKey) : RowSet :=
  if k = seedKey p then p.argument.body.seed
  else if k ∈ rosterKeys p then actual else fun _ => False

theorem row_pointwise_of_key_mem659 (p : InputRead) (actual : RowSet) (k : RowKey)
    (member : k ∈ rosterKeys p) (notSeed : k ≠ seedKey p) :
    leastExtension p actual k = actual := by
  simp [leastExtension,member,notSeed]

theorem least_source_eq (p : InputRead) (actual : RowSet) :
    leastExtension p actual (sourceKey p) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (by simp [rosterKeys]) (by simp [sourceKey,seedKey])

theorem least_argument_eq (p : InputRead) (actual : RowSet) :
    leastExtension p actual (argumentKey p) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (by simp [rosterKeys]) (by simp [argumentKey,seedKey])

theorem least_head_eq (p : InputRead) (actual : RowSet) (h : HeadRead) (m : h ∈ p.loaded) :
    leastExtension p actual (.head h.headerSite) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,m,by simp⟩)) (by simp [seedKey])

theorem least_binder_eq (p : InputRead) (actual : RowSet) (h : HeadRead) (m : h ∈ p.loaded) :
    leastExtension p actual (.binder h.binderSite) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,m,by simp⟩)) (by simp [seedKey])

theorem least_extension_is_source_model659 (p : InputRead) (actual : RowSet)
    (lower : subRow p.argument.body.seed actual) :
    SourceRosterRows p (leastExtension p actual) := by
  refine ⟨⟨by simp [leastExtension,seedKey],?_,?_⟩,?_⟩
  · change subRow p.argument.body.seed (leastExtension p actual (sourceKey p))
    rw [least_source_eq]
    exact lower
  · change leastExtension p actual (argumentKey p) = leastExtension p actual (sourceKey p)
    rw [least_argument_eq,least_source_eq]
  · intro h m
    change leastExtension p actual (.head h.headerSite) = leastExtension p actual (.binder h.binderSite) ∧
      subRow (leastExtension p actual (argumentKey p)) (leastExtension p actual (.head h.headerSite))
    rw [least_head_eq _ _ _ m,least_binder_eq _ _ _ m,least_argument_eq]
    exact ⟨rfl,fun _ e => e⟩

theorem least_extension_is_least659 (p : InputRead) (actual : RowSet) (r : GlobalRows)
    (model : SourceRosterRows p r) (fixed : r (argumentKey p) = actual) :
    ∀ k, subRow (leastExtension p actual k) (r k) := by
  intro k
  obtain ⟨⟨seed,_,sameSource⟩,byHead⟩ := model
  by_cases sk : k = seedKey p
  · subst k
    have eq : r (seedKey p) = p.argument.body.seed := seed
    rw [show leastExtension p actual (seedKey p) = p.argument.body.seed by simp [leastExtension],eq]
    exact fun _ h => h
  · by_cases member : k ∈ rosterKeys p
    · rw [row_pointwise_of_key_mem659 _ _ _ member sk]
      rcases List.mem_append.mp member with front | heads
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at front
        rcases front with e|e|e
        · exact False.elim (sk e)
        · subst k
          change subRow actual (r (.copiedSource p.argument.constructorSite))
          rw [← sameSource]
          exact fun f h => fixed.symm ▸ h
        · subst k
          exact fun f h => fixed.symm ▸ h
      · obtain ⟨j,m,which⟩ := List.mem_flatMap.mp heads
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which
        have above := byHead j m
        rcases which with e|e
        · subst k
          exact fun f h => above.2 f (fixed.symm ▸ h)
        · subst k
          exact fun f h => above.1 ▸ (above.2 f (fixed.symm ▸ h))
    · simp [leastExtension,sk,member,subRow]

/-- The checked graph characterizes the complete range of possible actual
rows. Among all solutions for any specified permissible actual row,
there is a pointwise least one. -/
theorem checked_graph_has_least_extension659 {files : List OriginalFile}
    {q : OriginalOccurrence} {g : SharedGraph} (checked : checkGraph files q g = true) :
    ∃ p, SourceIngress files q p ∧
      ∀ actual, subRow p.argument.body.seed actual →
        (leastExtension p actual) (seedKey p) = p.argument.body.seed ∧
        (leastExtension p actual) (argumentKey p) = actual ∧
        GlobalModel g.flows (leastExtension p actual) ∧
        ∀ r, r (seedKey p) = p.argument.body.seed → r (argumentKey p) = actual →
          GlobalModel g.flows r → ∀ k, subRow (leastExtension p actual k) (r k) := by
  obtain ⟨p,source,_,models⟩ := checked_graph_original_all_models659 checked
  refine ⟨p,source,?_⟩
  intro actual lower
  have mod := (models _).mp (least_extension_is_source_model659 p actual lower)
  exact ⟨mod.1,least_argument_eq p actual,mod.2,fun r seed arg edges =>
    least_extension_is_least659 p actual r ((models r).mpr ⟨seed,edges⟩) arg⟩

#print axioms least_extension_is_source_model659
#print axioms least_extension_is_least659
#print axioms checked_graph_has_least_extension659
end C659
