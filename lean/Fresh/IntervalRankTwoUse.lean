import Fresh.IntervalRankTwo

/-! A consumer sees one scheme per projected field. Two projections
    share the struct parameters but choose private instances, including
    on repeated use of the same field. -/
namespace Fresh.Interval.RankTwo
open Named (Term Value eval)
open LetPoly (Entry Expr Formula)
open Universal (Agree)

def Projects (params : List Nat) (ρ : Named.Env) (f : Field) (u : Value) :=
  ∃ σ, Agree params σ ρ ∧ u = eval σ f.ty

def context (r : Record) (ρ : Named.Env) := r.fields.map (Projects r.params ρ)

def entry (params : List Nat) (f : Field) : Entry := .poly params f.ty []

theorem context_exact (d r ρ) :
    LetPoly.context d (r.fields.map (entry r.params)) ρ = context r ρ := by
  simp only [LetPoly.context,context,List.map_map]
  apply List.map_congr_left
  intro f _
  funext t
  apply propext
  simp [entry,Entry.Types,Projects,Agree,Center.Satisfies]

theorem projection {d r ρ} (made : check d r ρ = true) {f} (m : f ∈ r.fields)
    {u} (h : Projects r.params ρ f u) :
    LetPoly.Typing d (Universal.assumptions r.inputs ρ) f.rhs u := by
  obtain ⟨σ,a,rfl⟩ := h
  exact (check_exact _ _ _).mp made _ m σ a

def scheme (params : List Nat) (ρ : Named.Env) (f : Field) :=
  LetPoly.signature [] (close params ρ f.ty) []

theorem scheme_exact (params ρ f d τ t) :
    LetPoly.Offers (scheme params ρ f) d τ t ↔ Projects params ρ f t := by
  rw [scheme,LetPoly.signature_exact]
  constructor
  · rintro ⟨σ,_,_,rfl⟩
    exact ⟨_,fixed params ρ σ,close_exact _ _ _ _⟩
  · rintro ⟨σ,eq,rfl⟩
    exact ⟨σ,by simp,by simp [Center.Satisfies],by rw [close_exact,recover eq]⟩

theorem schemes (d r ρ τ) :
    LetPoly.interpret d (r.fields.map (scheme r.params ρ)) τ = context r ρ := by
  simp only [LetPoly.interpret,context,List.map_map]
  exact List.map_congr_left fun _ _ => funext fun _ => propext (scheme_exact _ _ _ _ _ _)

def infer (d : Center.Declarations) (r : Record) (ρ : Named.Env) (e : LetPoly.Expr) :=
  if check d r ρ then LetPoly.infer d (r.fields.map (scheme r.params ρ)) e else none

def Typable (d : Center.Declarations) (r : Record) (ρ : Named.Env) (e : LetPoly.Expr) (t : Value) :=
  Builds d r ρ ∧ LetPoly.Typing d (context r ρ) e t

theorem principal (d r ρ e t) (τ : Named.Env) :
    (∃ p, infer d r ρ e = some p ∧ LetPoly.Offers p d τ t) ↔ Typable d r ρ e t := by
  unfold infer Typable
  split
  · rename_i ok
    rw [LetPoly.principal,schemes,and_iff_right ((check_exact _ _ _).mp ok)]
  · rename_i bad
    simp [mt (check_exact _ _ _).mpr bad]

theorem rejection (d r ρ e) :
    infer d r ρ e = none ↔ ¬ ∃ t, Typable d r ρ e t := by
  unfold infer Typable
  split
  · rename_i ok
    rw [LetPoly.rejection]
    letI : Nonempty Named.Env := ⟨ρ⟩
    simp [(check_exact _ _ _).mp ok,schemes]
  · rename_i bad
    simp [mt (check_exact _ _ _).mpr bad]

def admits (d r ρ e t) :=
  (infer d r ρ e).any fun p => LetPoly.admits p d (fun _ => .any) t

theorem admits_exact (d r ρ e t) : admits d r ρ e t = true ↔ Typable d r ρ e t := by
  simp only [admits,Option.any_eq_true,LetPoly.admits_exact,principal]

/-- A single check covers the constructor and a consumer with a
    declared result for every specialization of the record. -/
def genericUse (d : Center.Declarations) (r : Record) (e : LetPoly.Expr) (t : Term) :=
  generic d r && Universal.accepts d (r.fields.map (entry r.params)) e t

theorem genericUse_exact (d r e t) :
    genericUse d r e t = true ↔ ∀ ρ, Typable d r ρ e (eval ρ t) := by
  simp only [genericUse,Bool.and_eq_true,generic_exact,Universal.accepts_exact,context_exact,
    Typable,forall_and]

end Fresh.Interval.RankTwo
