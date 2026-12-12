import Fresh.IntervalAlternatives

/-!
An exported scheme keeps obligations inside the very same binders as
the constraints that mention their receivers. Projecting first and
checking the obligations separately would lose this sharing.
-/
namespace Fresh.Interval.Scc.Constrained
open LetPoly (Formula)
open Named (Value Term eval)

abbrev Mode := Option Catalog

def Guard.Required (r : Guard) (v : Center.Declarations) (mode : Mode) (σ : Named.Env) :=
  ∀ cat, mode = some cat → r.Holds v cat σ

inductive Scheme where
  | base (p : Formula)
  | guard (r : Guard)
  | both (left right : Scheme)
  | use (source : Scheme) (ty : Term)
  | exportAs (captured : List Nat) (ty : Term) (body : Scheme)
  deriving Repr

namespace Scheme

def all : List Scheme → Scheme
  | [] => .base (.free [])
  | p :: ps => p.both (all ps)

def instantiate (v : Center.Declarations) (mode : Mode) : Scheme → Family
  | .base p => [p]
  | .guard r => match mode with
    | none => [.free []]
    | some cat => r.choices cat
  | .both p q => Family.both (instantiate v mode p) (instantiate v mode q)
  | .use p ty => Family.use (instantiate v mode p) ty
  | .exportAs cap ty p =>
    (instantiate v mode p).map fun q => project cap ty (LetPoly.save v q)

def Sat (p : Scheme) (v mode σ) := Family.Sat (instantiate v mode p) v σ
def Offers (p : Scheme) (v mode ρ t) := Family.Gives (instantiate v mode p) v ρ t

def admits (p : Scheme) (v : Center.Declarations) (cat : Catalog) (ρ : Named.Env) (t : Value) :=
  (instantiate v (some cat) p).any fun q => LetPoly.admits q v ρ t

theorem admits_exact (p : Scheme) (v cat ρ t) :
    p.admits v cat ρ t = true ↔ p.Offers v (some cat) ρ t := by
  simp only [admits,List.any_eq_true,LetPoly.admits_exact,Offers,Family.Gives]

theorem base_exact (p v mode σ) : (base p).Sat v mode σ ↔ p.Sat v σ :=
  Family.one _ _ _

theorem guard_exact (r v mode σ) : (guard r).Sat v mode σ ↔ r.Required v mode σ := by
  cases mode with
  | none => simp [Sat,instantiate,Family.one,Formula.free_exact,Center.Satisfies,Guard.Required]
  | some cat => simp [Sat,instantiate,Guard.choices_exact,Guard.Required]

theorem both_exact (p q v mode σ) :
    (both p q).Sat v mode σ ↔ p.Sat v mode σ ∧ q.Sat v mode σ :=
  Family.both_exact _ _ _ _

theorem all_exact (ps v mode σ) :
    (all ps).Sat v mode σ ↔ ∀ p ∈ ps, p.Sat v mode σ := by
  induction ps with
  | nil => simp [all,base_exact,Formula.free_exact,Center.Satisfies]
  | cons p ps ih => simp only [all,both_exact,ih,List.forall_mem_cons]

theorem use_exact (p ty v mode σ) :
    (use p ty).Sat v mode σ ↔ ∃ t, p.Offers v mode σ t ∧ Center.Le v t (eval σ ty) :=
  Family.use_exact _ _ _ _

theorem export_exact (cap ty p v mode ρ t) :
    (exportAs cap ty p).Offers v mode ρ t ↔ ∃ σ : Named.Env,
      (∀ k ∈ cap, σ k = ρ k) ∧ p.Sat v mode σ ∧ t = eval σ ty := by
  simp only [Offers,instantiate,Family.Gives]
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨σ,agree,s,eq⟩ := (project_exact _ _ _ _ _ _).mp h
    exact ⟨_,agree,⟨_,m,(LetPoly.save_exact _ _ _).mp s⟩,eq⟩
  · rintro ⟨σ,agree,⟨q,m,s⟩,eq⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,(project_exact _ _ _ _ _ _).mpr
      ⟨_,agree,(LetPoly.save_exact _ _ _).mpr s,eq⟩⟩

end Scheme

/-- One witness for the entire SCC. Obligations of all its members
    must hold in that witness. External uses have independent witnesses. -/
def At (p : Program) (rs : List Guard) (mode : Mode) : Nat → Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ p.names ∧ ∃ σ : Named.Env,
      (∀ k ∈ p.captured, σ k = ρ k) ∧ p.Checks i (At p rs mode n) σ ∧
      (∀ r ∈ rs, p.Inside i r.dot.site.caller → r.Required p.variance mode σ) ∧
      t = eval σ (p.ty i)

def Instance (p : Program) (rs : List Guard) (mode : Mode) : Context :=
  fun i ρ t => ∃ n, At p rs mode n i ρ t

variable {p : Program} {rs : List Guard} {mode : Mode} {i n m : Nat} {ρ : Named.Env} {t : Value}

theorem higher (h : At p rs mode n i ρ t) (le : n ≤ m) : At p rs mode m i ρ t := by
  induction n generalizing i ρ t m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ m =>
      obtain ⟨dec,σ,cap,⟨bs,cs⟩,need,eq⟩ := h
      refine ⟨dec,σ,cap,⟨bs,?_⟩,need,eq⟩
      intro c e src
      rcases cs c e src with int | ⟨ext,u,sub,ty⟩
      · exact .inl int
      · exact .inr ⟨ext,u,ih sub (Nat.le_of_succ_le_succ le),ty⟩

theorem forget (h : At p rs mode n i ρ t) : p.At n i ρ t := by
  induction n generalizing i ρ t with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨dec,σ,cap,⟨bs,cs⟩,_,eq⟩ := h
    refine ⟨dec,σ,cap,⟨bs,?_⟩,eq⟩
    intro c e src
    rcases cs c e src with int | ⟨ext,u,sub,ty⟩
    · exact .inl int
    · exact .inr ⟨ext,u,ih sub,ty⟩

theorem abstract_exact (p rs i ρ t) : Instance p rs none i ρ t ↔ p.Instance i ρ t := by
  apply exists_congr
  intro n
  constructor
  · exact forget
  · intro h
    induction n generalizing i ρ t with
    | zero => contradiction
    | succ n ih =>
      obtain ⟨dec,σ,cap,⟨bs,cs⟩,eq⟩ := h
      refine ⟨dec,σ,cap,⟨bs,?_⟩,by simp [Guard.Required],eq⟩
      intro c e src
      rcases cs c e src with int | ⟨ext,u,sub,ty⟩
      · exact .inl int
      · exact .inr ⟨ext,u,ih _ _ _ sub,ty⟩

end Fresh.Interval.Scc.Constrained
