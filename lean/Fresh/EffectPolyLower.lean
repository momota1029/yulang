import Fresh.EffectPolyCompile

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


/-- The empty instruction list still sees the primitive nodes of the
    original declaration. -/
theorem Lambda.Valid.bare {f : Lambda} {Γ a} {m : Graph 0 S} {v : Ref k → S}
    (h : f.Valid Γ a m v) :
    RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v := by
  obtain ⟨sig,_,real,_⟩ := h
  intro i
  cases i using Fin.cases with
  | zero => exact real 0
  | succ i =>
    cases i using Fin.cases with
    | zero => exact real (Fin.succ 0)
    | succ j => exact fun bad => False.elim (bad rfl)

def stage {A : Type} : Option A → Stage A
  | none => .fail
  | some x => .ready x

theorem staged {A : Type} (p : Option A) (q) : stage p = .ready q ↔ p = some q := by
  cases p <;> simp [stage]

namespace Block
variable (e : Block)

def lower : Code e.size :=
  join (stage (e.fn.declare (frozen e.captured) (first (fresh e.count)))) fun _ =>
    e.body.compile e.fn (frozen e.captured) (token e.count) (initial e.captured)
      (last (fresh e.count))

theorem lower_exact (z n s) (m : Graph 0 S) (v) :
    (∃ q, e.lower = .ready (q,n) ∧ q.focus = z ∧ q.Models s m v) ↔ e.Typing z n m v := by
  change Models e.lower s m v ⟨z,n⟩ ↔ _
  have u : Unique (last (m := e.fn.count) (l := e.body.count e.fn) (fresh e.count)) :=
    (unique _).split.2
  rw [lower,join_exact (n := e.fn.count) (j := e.body.count e.fn) _ (unique _) _ _
    (fun q h => e.fn.declare_owned _ _ ((staged ..).mp h)) (fun _ => e.body.owns _ _ _ _ _)]
  constructor
  · rintro ⟨q,ok,model,steps⟩
    have valid := (e.fn.declare_exact ..).mp ⟨q,(staged ..).mp ok,model⟩
    exact ⟨valid,(e.body.exact _ _ _ _ _ u _ _ _ _ valid.bare).mp steps⟩
  · rintro ⟨valid,steps⟩
    obtain ⟨q,ok,sat⟩ := (e.fn.declare_exact _ _ s _ _).mpr valid
    exact ⟨q,(staged ..).mpr ok,sat,(e.body.exact _ _ _ _ _ u _ _ _ _ valid.bare).mpr steps⟩

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
