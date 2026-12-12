import Fresh.IntervalLetSolver

/-!
Check an arbitrary finite collection of later uses simultaneously.
Each demand has its own target (slot 0). The ambient centers (slot
i+1) have one assignment across all demands and the original RHS.
-/
namespace Fresh.Interval.LetPoly
open Center (Declarations)

abbrev Demands := List Center.System

/-- In the computed case a use can widen the one shared result. -/
def Joint (d : Declarations) (Γ : Context) (e : Expr) (qs : Demands) (ρ : Named.Env) :=
  if e.isValue then
    (∃ a, Typing d Γ e a) ∧
    ∀ q ∈ qs, ∃ t, Typing d Γ e t ∧ Center.Satisfies d q (push t ρ)
  else
    ∃ a, Typing d Γ e a ∧
      ∀ q ∈ qs, ∃ t, Center.Le d a t ∧ Center.Satisfies d q (push t ρ)

private def gather (p : Formula) : List Formula → Formula
  | [] => .free []
  | q :: qs => (p.both q).hide.both (gather p qs)

private theorem gather_exact (p fs d ρ) :
    (gather p fs).Sat d ρ ↔ ∀ f ∈ fs, ∃ t, Offers p d ρ t ∧ Offers f d ρ t := by
  induction fs with
  | nil => simp [gather,Formula.free_exact,Center.Satisfies]
  | cons f fs ih =>
    simp only [gather,Formula.both_exact,Formula.hide_exact,ih,List.forall_mem_cons,Offers]

structure Saved where
  value : Bool
  scheme : Formula

def prepare (d : Declarations) (Δ : Bindings) (e : Expr) :=
  (infer d Δ e).map (Saved.mk e.isValue)

def batch (s : Saved) (qs : Demands) : Formula :=
  let p := s.scheme
  let fs := qs.map Formula.free
  if s.value then p.hide.both (gather p fs)
  else (p.both (gather (use shared) (fs.map shift))).hide

private theorem param (d a ρ t) :
    Offers (use shared) d (push a ρ) t ↔ Center.Le d a t := by
  rw [use_exact]
  simp [Offers,shared,Formula.free_exact,Center.Satisfies,Center.Meaning,push]

variable {d : Declarations} {Δ : Bindings} {e : Expr} {s : Saved}

theorem batch_exact {s} (run : prepare d Δ e = some s) (qs ρ) :
    (batch s qs).Sat d ρ ↔ Joint d (interpret d Δ ρ) e qs ρ := by
  obtain ⟨p,ok,rfl⟩ := Option.map_eq_some_iff.mp run
  have root (a) : p.Sat d (push a ρ) ↔ Typing d (interpret d Δ ρ) e a :=
    infer_exact ok ρ a
  have free (q t) :
      Offers (.free q) d ρ t ↔ Center.Satisfies d q (push t ρ) := Formula.free_exact _ _ _
  cases h : e.isValue <;>
    simp only [batch,Joint,h,Bool.false_eq_true,↓reduceIte,Formula.both_exact,Formula.hide_exact,
      gather_exact,List.forall_mem_map,root,infer_exact ok,shift_exact,param,free]

/-- Run against a saved scheme without regenerating the expression. -/
def checkUses (d : Declarations) (s : Saved) (qs : Demands) :=
  (Center.solve d (batch s qs).clauses).map fun σ => σ ∘ outer

def checkLet (d : Declarations) (Δ : Bindings) (e : Expr) (qs : Demands) :=
  (prepare d Δ e).bind fun s => checkUses d s qs

theorem uses_sound (ok : prepare d Δ e = some s) {qs ρ}
    (run : checkUses d s qs = some ρ) :
    Joint d (interpret d Δ ρ) e qs ρ := by
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp run
  exact (batch_exact ok _ _).mp ⟨σ ∘ inner,by rw [unpack]; exact Center.solve_sound h⟩

theorem uses_exact (ok : prepare d Δ e = some s) (qs) :
    (∃ ρ, checkUses d s qs = some ρ) ↔ ∃ ρ, Joint d (interpret d Δ ρ) e qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,uses_sound ok h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨τ,sat⟩ := (batch_exact ok _ _).mpr h
    obtain ⟨σ,run⟩ := (Center.solve_exact _ _).mpr ⟨_,sat⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,run,rfl⟩⟩

theorem checkLet_sound {qs ρ} (run : checkLet d Δ e qs = some ρ) :
    Joint d (interpret d Δ ρ) e qs ρ := by
  obtain ⟨p,ok,h⟩ := Option.bind_eq_some_iff.mp run
  exact uses_sound ok h

theorem checkLet_exact (d Δ e qs) :
    (∃ ρ, checkLet d Δ e qs = some ρ) ↔ ∃ ρ, Joint d (interpret d Δ ρ) e qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,checkLet_sound h⟩
  · rintro ⟨ρ,h⟩
    have rhs : ∃ t, Typing d (interpret d Δ ρ) e t := by
      unfold Joint at h
      split at h
      · exact h.1
      · obtain ⟨t,m,_⟩ := h; exact ⟨t,m⟩
    obtain ⟨t,ty⟩ := rhs
    obtain ⟨p,ok,_⟩ := (principal _ _ _ _ _).mpr ty
    have ready : prepare d Δ e = some ⟨e.isValue,p⟩ := Option.map_eq_some_iff.mpr ⟨p,ok,rfl⟩
    rw [checkLet,ready,Option.bind_some]
    exact (uses_exact ready _).mpr ⟨ρ,h⟩

end Fresh.Interval.LetPoly
