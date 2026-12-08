import Yulang.I144ValueLetC691

/-! Relates a source-selected disjunction in a lambda to the actual
order of normalisation. This uses no type-table case split. -/
namespace Yulang.I144.C691.BranchProvenance
open Core.PresenceGeneration (CompTerm)
open CommonEffectPresence (fresh₀ fresh₁ lift₂)
open CommonEffectFormula (Formula)
open CommonEffectClauseNormalisation (normalise product)
open CommonEffectClauses (Clause)
open Yulang.I141.C675 (eraseZeroUniversals)
open C691.ValueLet (underLambda)

theorem product_append_left (l r c : List (Clause s α)) :
    product (l ++ r) c = product l c ++ product r c := by
  simp only [product,List.flatMap_append]

theorem lambda_split (l r : Formula s (Option (Option α))) (out : CompTerm α)
    (cs : List (Clause s α))
    (h : normalise (eraseZeroUniversals (underLambda (.or l r) out)) = some cs) :
    ∃ ls rs, normalise (eraseZeroUniversals (underLambda l out)) = some ls ∧
      normalise (eraseZeroUniversals (underLambda r out)) = some rs ∧ cs = ls ++ rs := by
  let c : Formula s (Option (Option α)) :=
    Formula.compLe (CompTerm.pure (CompTerm.arrow fresh₀ fresh₁)) (lift₂ out)
  change normalise (.existsSlot (.existsSlot (.and (.or (eraseZeroUniversals l)
    (eraseZeroUniversals r)) (eraseZeroUniversals c)))) = some cs at h
  cases hl : normalise (eraseZeroUniversals l) with
  | none => simp [normalise,hl] at h
  | some ls =>
    cases hr : normalise (eraseZeroUniversals r) with
    | none => simp [normalise,hl,hr] at h
    | some rs =>
      cases hc : normalise (eraseZeroUniversals c) with
      | none => simp [normalise,hl,hr,hc] at h
      | some tail =>
        change Option.map (List.map Clause.close)
          (Option.map (List.map Clause.close) (do
            return product (← (do return (← normalise (eraseZeroUniversals l)) ++
              (← normalise (eraseZeroUniversals r)))) (← normalise (eraseZeroUniversals c)))) = some cs at h
        rw [hl,hr,hc] at h
        let pack (xs : List (Clause s (Option (Option α)))) : List (Clause s α) :=
          ((product xs tail).map Clause.close).map Clause.close
        change some (pack (ls ++ rs)) = some cs at h
        have eq := Option.some.inj h
        refine ⟨pack ls,pack rs,?_,?_,?_⟩
        · change Option.map (List.map Clause.close)
            (Option.map (List.map Clause.close) ((normalise (eraseZeroUniversals l)).bind
              (fun xs => (normalise (eraseZeroUniversals c)).map (product xs)))) = _
          rw [hl,hc]
          rfl
        · change Option.map (List.map Clause.close)
            (Option.map (List.map Clause.close) ((normalise (eraseZeroUniversals r)).bind
              (fun xs => (normalise (eraseZeroUniversals c)).map (product xs)))) = _
          rw [hr,hc]
          rfl
        · rw [← eq]
          simp only [pack,product_append_left,List.map_append]

end Yulang.I144.C691.BranchProvenance
