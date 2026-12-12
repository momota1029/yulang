import Fresh.EffectNestedModel

namespace Fresh.Effect.Branch.Regular.Nested
open Yulang
variable {n k : Nat} {State : Type}

def Answer.Matches (a : Answer n k) (m : Graph n State) (v : Ref k → State) :=
  ∃ param : Ref k → Layer n State,
    RegularNestedModels.Equivalent (a.types.instantiate m param) Structural.rowLe
      Sum.inl (fun i => Sum.inr (v i))

namespace Problem
variable (p : Problem n k) {a : Answer n k}

theorem solved (ok : p.infer = some a) :
    ∃ cs cache, p.batch.edges = some cs ∧
      NestedValueSolver.solve Structural.rowCheck (layout p.nodes) cs = some cache ∧
      a = ⟨p.batch.table,⟨layout p.nodes,cache,p.focus⟩⟩ := by
  obtain ⟨cs,e,t,h,rfl⟩ := (p.inferred_iff a).mp ok
  obtain ⟨cache,s,rfl⟩ := (RegularSchemeInference.infer_some_iff ..).mp h
  exact ⟨cs,cache,e,s,rfl⟩

theorem capacity (ok : p.infer = some a) :
    a.types.cache.length ≤ (k + 2) * (k + 2) := by
  obtain ⟨cs,cache,_,h,rfl⟩ := p.solved ok
  obtain ⟨rfl,_⟩ := (NestedValueSolver.solve_some_iff ..).mp h
  exact NestedValueSolver.saturate_capacity ..

/-- Exact for all nodes simultaneously, up to mutual subtyping. -/
theorem models_exact (ok : p.infer = some a) (m : Graph n State) (v) :
    a.Matches m v ↔ ∃ s, p.Models s m v := by
  obtain ⟨cs,cache,e,h,rfl⟩ := p.solved ok
  rw [← p.model_iff e]
  exact (RegularValueCoalescing.solve_models_exact Structural.rowCheck Structural.rowLe
    row_refl row_trans Structural.row_exact _ _ _ h m v).symm

/-- The row projection is exact on symbolic paths, including recursive tails. -/
theorem output_exact (ok : p.infer = some a) (x) :
    accepts a.table p.batch.output x = true ↔
      ∀ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)),
        p.Models s m v → p.batch.output.read s x := by
  have member : p.batch.output ∈ p.batch.roots := .head _
  have table : a.table = p.batch.table := by
    obtain ⟨_,_,_,_,rfl⟩ := p.solved ok
    rfl
  rw [table,Batch.table]
  exact ⟨fun h _ _ _ _ sat => (read_forced member x).mp h _ sat.2.1,
    fun h => (accepts_exact ..).mpr ((exact_node member x).mpr
      (h _ _ _ _ (p.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom))))⟩

/-- An output type, allowing subsumption. Embed the target in the
    same graph as the solution before comparing their unfoldings. -/
def Instance (tg : Graph n State) (target : Layer n State) :=
  ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (embed : State → S) (s : Env (Ref k)),
    (∀ i, (tg i).map embed = m (embed i)) ∧ p.Models s m v ∧
      RegularValueTypes.Subtype m Structural.rowLe (m (v p.focus)) (target.map embed)

theorem principal (tg : Graph n State) (target : Layer n State) :
    (∃ ans, p.infer = some ans ∧ ans.types.Instance Structural.rowLe tg target) ↔
      p.Instance tg target := by
  have exactType (cs) := RegularSchemeInference.infer_principal_exact Structural.rowCheck
    Structural.rowLe row_refl row_trans Structural.row_exact (layout p.nodes) cs p.focus tg target
  constructor
  · rintro ⟨ans,h,inst⟩
    obtain ⟨cs,e,t,it,rfl⟩ := (p.inferred_iff ans).mp h
    obtain ⟨S,m,v,f,emb,sat,sub⟩ := (exactType cs).mp ⟨t,it,inst⟩
    obtain ⟨s,mdl⟩ := (p.model_iff e m v).mp sat
    exact ⟨S,m,v,f,s,emb,mdl,sub⟩
  · rintro ⟨S,m,v,f,s,emb,mdl,sub⟩
    obtain ⟨cs,e,sat⟩ := p.model_edges mdl
    obtain ⟨t,it,inst⟩ := (exactType cs).mpr ⟨S,m,v,f,emb,sat,sub⟩
    exact ⟨_,(p.inferred_iff _).mpr ⟨cs,e,t,it,rfl⟩,inst⟩

end Problem
end Fresh.Effect.Branch.Regular.Nested
