import Fresh.EffectNestedBatch

/-! Joint semantics before any reachability analysis or saturation.
    Row variables range over languages of finite paths. Structural variables
    range over states of one graph observed at every finite depth. -/
namespace Fresh.Effect.Branch.Regular.Nested
open Yulang

abbrev Graph (n : Nat) (State : Type) := RegularValueTypes.Graph (Events n) State
abbrev Layer (n : Nat) (State : Type) := RegularValueTypes.Layer (Events n) State

structure Problem (n k : Nat) where
  nodes : Nodes n k
  batch : Batch k
  focus : Ref k

structure Answer (n k : Nat) where
  table : RowGraph k
  types : RegularSchemeInference.Scheme (k + 2) (Events n)

variable {n k : Nat} {State : Type}

theorem row_refl (x : Events n) : Structural.rowLe x x := fun _ => id

theorem row_trans {x y z : Events n} (l : Structural.rowLe x y) (r : Structural.rowLe y z) :
    Structural.rowLe x z := fun _ m => r (l m)

def order (m : Graph n State) (v : Ref k → State) : Order k :=
  fun i j => RegularValueTypes.NodeSubtype m Structural.rowLe (v i) (v j)

namespace Problem
variable (p : Problem n k)

def Models (s : Env (Ref k)) (m : Graph n State) (v : Ref k → State) :=
  RegularNestedModels.Realizes (layout p.nodes) m Structural.rowLe v ∧
    p.batch.Meets (order m v) s

theorem model_iff {cs} (ok : p.batch.edges = some cs) (m : Graph n State) (v) :
    RegularNestedModels.Models Structural.rowLe (layout p.nodes) cs m v ↔
      ∃ s, p.Models s m v := by
  change (_ ∧ SatisfiesEdges (order m v) cs) ↔ _
  rw [p.batch.edge_models ok]
  exact ⟨fun ⟨r,s,h⟩ => ⟨s,r,h⟩,fun ⟨s,r,h⟩ => ⟨r,s,h⟩⟩

theorem model_edges {s} {m : Graph n State} {v} (h : p.Models s m v) :
    ∃ cs, p.batch.edges = some cs ∧
      RegularNestedModels.Models Structural.rowLe (layout p.nodes) cs m v := by
  obtain ⟨cs,e,sat⟩ := (p.batch.edges_exact _).mpr (p.batch.minimize h.2)
  exact ⟨cs,e,h.1,sat⟩

def infer : Option (Answer n k) :=
  p.batch.edges.bind fun cs =>
    (RegularSchemeInference.infer Structural.rowCheck (layout p.nodes) cs p.focus).map
      fun scheme => ⟨p.batch.table,scheme⟩

theorem inferred_iff (a) : p.infer = some a ↔
    ∃ cs, p.batch.edges = some cs ∧
      ∃ scheme, RegularSchemeInference.infer Structural.rowCheck (layout p.nodes) cs p.focus =
        some scheme ∧ Answer.mk p.batch.table scheme = a := by
  simp only [infer,Option.bind_eq_some_iff,Option.map_eq_some_iff]

theorem sound {a} (ok : p.infer = some a)
    (params : Graph n State) (param : Ref k → Layer n State) :
    p.Models p.batch.leastRows (a.types.instantiate params param) Sum.inl := by
  obtain ⟨cs,e,t,h,rfl⟩ := (p.inferred_iff a).mp ok
  obtain ⟨_,r,s⟩ := (p.model_iff e _ _).mp (RegularSchemeInference.infer_sound
    Structural.rowCheck Structural.rowLe (fun x y => (Structural.row_exact x y).mp)
    _ _ _ h params param)
  exact ⟨r,p.batch.minimize s⟩

theorem rejects : p.infer = none ↔
    ¬ ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)), p.Models s m v := by
  constructor
  · rintro h ⟨S,m,v,s,sat⟩
    obtain ⟨cs,e,mdl⟩ := p.model_edges sat
    rw [infer,e,Option.bind_some,Option.map_eq_none_iff] at h
    exact (RegularSchemeInference.infer_none_iff Structural.rowCheck Structural.rowLe
      row_refl row_trans Structural.row_exact _ cs p.focus).mp h ⟨S,m,v,mdl⟩
  · intro no
    cases h : p.infer with
    | none => rfl
    | some a => exact False.elim (no ⟨_,_,_,_,
        p.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)⟩)

theorem feasible : (∃ a, p.infer = some a) ↔
    ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)), p.Models s m v := by
  constructor
  · rintro ⟨_,ok⟩
    exact ⟨_,_,_,_,p.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · intro sat
    cases h : p.infer with
    | none => exact False.elim (p.rejects.mp h sat)
    | some a => exact ⟨a,rfl⟩

end Problem
end Fresh.Effect.Branch.Regular.Nested
