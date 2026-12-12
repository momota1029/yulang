import Fresh.EffectNestedPlan

/-! Add a new use of the output and new structural bounds to a
    successful answer. The row table is read only. -/
namespace Fresh.Effect.Branch.Regular.Nested
open Yulang
variable {n k : Nat} {S : Type}

def Policy.any : Policy k := ⟨fun _ _ => .pass,[]⟩

namespace Problem
variable (p : Problem n k) {a : Answer n k}

def more (a : Answer n k) (use : Policy k) (q : Nat) (extra : List (Edge k)) :=
  (translate (use.collect a.table p.batch.output q)).map
    fun cs => a.types.cache ++ extra ++ cs

def later (a : Answer n k) (use : Policy k) (q : Nat) (extra : List (Edge k) := []) :=
  (p.more a use q extra).bind fun cs =>
    (RegularSchemeInference.infer Structural.rowCheck a.types.graph cs a.types.output).map
      fun t => Answer.mk a.table t

def Extended (use : Policy k) (q : Nat) (extra : List (Edge k)) (s : Env (Ref k))
    (m : Graph n S) (v : Ref k → S) :=
  p.Models s m v ∧ SatisfiesEdges (order m v) extra ∧
    ∀ x, p.batch.output.read s x → use.Allows (order m v) q x

theorem more_exact (ok : p.infer = some a) (use q extra) (m : Graph n S) (v) :
    (∃ cs, p.more a use q extra = some cs ∧
      RegularNestedModels.Models Structural.rowLe a.types.graph cs m v) ↔
    ∃ s, p.Extended use q extra s m v := by
  obtain ⟨cs,cache,e,h,rfl⟩ := p.solved ok
  obtain ⟨rfl,_⟩ := (NestedValueSolver.solve_some_iff ..).mp h
  have member : p.batch.output ∈ p.batch.roots := .head _
  have reaches :
      (∃ xs, translate (use.collect p.batch.table p.batch.output q) = some xs ∧
        SatisfiesEdges (order m v) xs) ↔
      ∀ x, p.batch.output.read p.batch.leastRows x → use.Allows (order m v) q x := by
    rw [translate_exact,Batch.table,run,Policy.collect_exact]
    exact ⟨fun f x b => f x ((exact_node member x).mpr b),
      fun f x b => f x ((exact_node member x).mp b)⟩
  have split (ys zs : List (Edge k)) : RegularNestedModels.Models Structural.rowLe
      (layout p.nodes) (ys ++ zs) m v ↔ RegularNestedModels.Models Structural.rowLe
      (layout p.nodes) ys m v ∧ SatisfiesEdges (order m v) zs := by
    simp only [RegularNestedModels.Models,RegularNestedModels.Satisfies,List.forall_mem_append,
      SatisfiesEdges,order,and_assoc]
  have sat := RegularNestedModels.saturate_models_iff Structural.rowLe row_refl row_trans
    (layout p.nodes) cs m v
  simp only [more,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨xs,emit,rfl⟩,model⟩
    obtain ⟨sat',tail⟩ := (split ..).mp model
    obtain ⟨old,new⟩ := (split ..).mp sat'
    obtain ⟨s,r,b⟩ := (p.model_iff e m v).mp (sat.mp old)
    exact ⟨_,⟨r,p.batch.minimize b⟩,new,reaches.mp ⟨xs,emit,tail⟩⟩
  · rintro ⟨s,model,new,req⟩
    obtain ⟨xs,emit,tail⟩ := reaches.mpr fun x b =>
      req x (monotone (minimum model.2.1 p.batch.roots) _ x b)
    exact ⟨_,⟨xs,emit,rfl⟩,(split ..).mpr ⟨(split ..).mpr
      ⟨sat.mpr ((p.model_iff e m v).mpr ⟨s,model⟩),new⟩,tail⟩⟩

theorem later_exact (ok : p.infer = some a) (use q extra) :
    (∃ ans, p.later a use q extra = some ans) ↔
    ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)),
      p.Extended use q extra s m v := by
  simp only [later,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,cs,e,t,it,rfl⟩
    have h := RegularSchemeInference.infer_sound Structural.rowCheck Structural.rowLe
      (fun x y => (Structural.row_exact x y).mp) _ _ _ it (fun _ : Unit => .bottom)
      (fun _ => .bottom)
    exact ⟨_,_,_,(p.more_exact ok use q extra _ _).mp ⟨cs,e,h⟩⟩
  · rintro ⟨S,m,v,s,h⟩
    obtain ⟨cs,e,mdl⟩ := (p.more_exact ok use q extra m v).mpr ⟨s,h⟩
    cases it : RegularSchemeInference.infer Structural.rowCheck a.types.graph cs a.types.output with
    | some t => exact ⟨_,cs,e,t,it,rfl⟩
    | none => exact False.elim ((RegularSchemeInference.infer_none_iff Structural.rowCheck
        Structural.rowLe row_refl row_trans Structural.row_exact _ _ _).mp it ⟨S,m,v,mdl⟩)

end Problem
end Fresh.Effect.Branch.Regular.Nested
