import Yulang.I143SymbolicDiagonal680
import Yulang.I143ScopedLower678

/-! Symbolic feasibility for *many* signed comparisons sharing the
remaining axis. Independent successes do not suffice: every lower
endpoint must fit every upper endpoint. No concrete test sampling,
no decision procedure for a general residual formula. -/
namespace Yulang.I143.C680.SharedSandwich

open Common (Ty Row arrow Subtype rowLe)
open Yulang.I143.C679.NoFiniteProbes (inner)
open CommonEffectTypeNormalisation (bottom_subtype)
open CommonEffectUniversalArms (union_le_iff)

def join : List Ty → Ty
  | [] => .bottom
  | a :: tail => .union a (join tail)

theorem join_exact (leaves : List Ty) (u : Ty) :
    Subtype (join leaves) u ↔ ∀ a ∈ leaves, Subtype a u := by
  induction leaves with
  | nil => simp [join,bottom_subtype]
  | cons a tail ih =>
    exact (union_le_iff _ _ _).trans ((and_congr Iff.rfl ih).trans (by
      simp only [List.mem_cons,or_imp,forall_and,forall_eq]))

theorem feasible (lowers uppers : List Ty) :
    (∃ a, (∀ l ∈ lowers, Subtype l a) ∧ (∀ u ∈ uppers, Subtype a u)) ↔
      ∀ l ∈ lowers, ∀ u ∈ uppers, Subtype l u := by
  constructor
  · rintro ⟨a,lo,hi⟩ l lm u um
    exact Common.subtype_trans (lo l lm) (hi u um)
  · intro sandwich
    refine ⟨join lowers,(join_exact _ _).mp (Common.subtype_refl _),?_⟩
    intro u um
    exact (join_exact _ _).mpr (fun l lm => sandwich l lm u um)

inductive Direction where
  | belowIdentity
  | aboveIdentity
  deriving DecidableEq

structure Observation where
  side : Direction
  argument : Ty
  result : Ty
  incoming : Row
  outgoing : Row

def Observation.ty (o : Observation) : Ty := arrow o.argument o.incoming o.result o.outgoing

def Observation.holds (o : Observation) (a : Ty) : Prop :=
  match o.side with
  | .belowIdentity => Subtype o.ty (inner a)
  | .aboveIdentity => Subtype (inner a) o.ty

def Observation.lower (o : Observation) : Ty :=
  match o.side with
  | .belowIdentity => o.result
  | .aboveIdentity => o.argument

def Observation.upper (o : Observation) : Ty :=
  match o.side with
  | .belowIdentity => o.argument
  | .aboveIdentity => o.result

def Observation.rows (o : Observation) : Prop :=
  match o.side with
  | .belowIdentity => rowLe o.outgoing Common.rowEmpty
  | .aboveIdentity => rowLe o.incoming Common.rowEmpty

theorem Observation.exact (o : Observation) (a : Ty) :
    o.holds a ↔ Subtype o.lower a ∧ Subtype a o.upper ∧ o.rows := by
  cases direction : o.side with
  | belowIdentity =>
    simp only [Observation.holds,Observation.lower,Observation.upper,Observation.rows,direction,Observation.ty,inner,Yulang.I143.C679.NoFiniteProbes.edge]
    refine (Common.common_arrow_iff _ _ _ _ _ _ _ _).trans ?_
    constructor
    · exact fun h => ⟨h.2.2.1,h.1,h.2.2.2⟩
    · rintro ⟨lo,hi,ro⟩
      exact ⟨hi,Common.rowEmpty_le _,lo,ro⟩
  | aboveIdentity =>
    simp only [Observation.holds,Observation.lower,Observation.upper,Observation.rows,direction,Observation.ty,inner,Yulang.I143.C679.NoFiniteProbes.edge]
    refine (Common.common_arrow_iff _ _ _ _ _ _ _ _).trans ?_
    constructor
    · exact fun h => ⟨h.1,h.2.2.1,h.2.1⟩
    · rintro ⟨lo,hi,ri⟩
      exact ⟨lo,ri,hi,Common.rowEmpty_le _⟩

def admissible (tests : List Observation) : Prop :=
  (∀ o ∈ tests, o.rows) ∧ ∀ p ∈ tests, ∀ q ∈ tests, Subtype p.lower q.upper

theorem all_exact (tests : List Observation) :
    (∃ a, ∀ o ∈ tests, o.holds a) ↔ admissible tests := by
  constructor
  · rintro ⟨a,all⟩
    exact ⟨fun o m => ((o.exact a).mp (all o m)).2.2,
      fun p m q n => Common.subtype_trans ((p.exact a).mp (all p m)).1
        ((q.exact a).mp (all q n)).2.1⟩
  · rintro ⟨rows,cross⟩
    have someValue := (feasible (tests.map Observation.lower) (tests.map Observation.upper)).mpr (by
      intro l lm u um
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lm
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp um
      exact cross p pm q qm)
    obtain ⟨a,lo,hi⟩ := someValue
    refine ⟨a,fun o m => (o.exact a).mpr ⟨?_,?_,rows o m⟩⟩
    · exact lo _ (List.mem_map.mpr ⟨o,m,rfl⟩)
    · exact hi _ (List.mem_map.mpr ⟨o,m,rfl⟩)

/-- The constructed witness is the least solution of the lower bounds.
It is not an inferred principal scheme for the whole program. -/
theorem choose (tests : List Observation) (admissible : admissible tests) :
    ∀ o ∈ tests, o.holds (join (tests.map Observation.lower)) := by
  intro o member
  exact (o.exact _).mpr
    ⟨(join_exact _ _).mp (Common.subtype_refl _) _ (List.mem_map.mpr ⟨o,member,rfl⟩),
     (join_exact _ _).mpr (by
       intro l lm
       obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lm
       exact admissible.2 p pm o member),
     admissible.1 o member⟩


open Core.PresenceGeneration (TyTerm RowTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C678.ScopedLower (conj conj_exact)

structure TermObservation (α : Type) where
  side : Direction
  argument : TyTerm α
  result : TyTerm α
  incoming : RowTerm α
  outgoing : RowTerm α

def TermObservation.eval (o : TermObservation α) (e : α → Computation) : Observation :=
  ⟨o.side,o.argument.eval Common.model e,o.result.eval Common.model e,
    o.incoming.eval Common.model e,o.outgoing.eval Common.model e⟩

def TermObservation.lower (o : TermObservation α) : TyTerm α :=
  match o.side with | .belowIdentity => o.result | .aboveIdentity => o.argument

def TermObservation.upper (o : TermObservation α) : TyTerm α :=
  match o.side with | .belowIdentity => o.argument | .aboveIdentity => o.result

def TermObservation.guardedRow (o : TermObservation α) : RowTerm α :=
  match o.side with | .belowIdentity => o.outgoing | .aboveIdentity => o.incoming

def TermObservation.observe (o : TermObservation α) : Formula s (α ⊕ Fin 1) :=
  let a : TyTerm (α ⊕ Fin 1) := .var (.inr 0)
  let self := TyTerm.arrow a .empty a .empty
  let query := TyTerm.arrow (o.argument.rename Sum.inl) (o.incoming.rename Sum.inl)
    (o.result.rename Sum.inl) (o.outgoing.rename Sum.inl)
  match o.side with
  | .belowIdentity => .core (.tyLe query self)
  | .aboveIdentity => .core (.tyLe self query)

theorem TermObservation.observe_exact (o : TermObservation α) (e : α → Computation)
    (ls : Fin 1 → Ty) : (o.observe (s := s)).Holds (localEnv e ls) ↔ (o.eval e).holds (ls 0) := by
  cases direction : o.side <;>
    simp [TermObservation.observe,TermObservation.eval,Observation.holds,Observation.ty,
      Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,TyTerm.eval_rename,
      RowTerm.eval_rename,RowTerm.eval,inner,
      Yulang.I143.C679.NoFiniteProbes.edge,localEnv,Core.PresenceGeneration.Comp.pure,direction] <;> rfl

def original (qs : List (TermObservation α)) : Formula s α :=
  .existsTypes 1 (conj (qs.map TermObservation.observe))

def compiled (qs : List (TermObservation α)) : Formula s α :=
  let rowTests := qs.map fun o => Formula.core (.rowLe o.guardedRow .empty)
  let typeTests := qs.flatMap (fun p => qs.map fun q => Formula.core (.tyLe p.lower q.upper))
  .and (conj rowTests) (conj typeTests)

private theorem original_exact (qs : List (TermObservation α)) (e : α → Computation) :
    (original (s := s) qs).Holds e ↔ ∃ a, ∀ o ∈ qs, (o.eval e).holds a := by
  change (∃ ls : Fin 1 → Ty, (conj (qs.map TermObservation.observe) : Formula s _).Holds
    (localEnv e ls)) ↔ _
  constructor
  · rintro ⟨ls,h⟩
    refine ⟨ls 0,fun o member => (o.observe_exact (s := s) e ls).mp ?_⟩
    exact (conj_exact _ _).mp h _ (List.mem_map.mpr ⟨o,member,rfl⟩)
  · rintro ⟨a,h⟩
    refine ⟨fun _ => a,(conj_exact _ _).mpr ?_⟩
    intro f found
    obtain ⟨o,member,rfl⟩ := List.mem_map.mp found
    exact (o.observe_exact (s := s) e (fun _ => a)).mpr (h o member)

private theorem rows_eval (o : TermObservation α) (e : α → Computation) :
    rowLe (o.guardedRow.eval Common.model e) Common.rowEmpty ↔ (o.eval e).rows := by
  cases direction : o.side <;>
    simp [TermObservation.guardedRow,TermObservation.eval,Observation.rows,direction]

private theorem ends_eval (p q : TermObservation α) (e : α → Computation) :
    Subtype (p.lower.eval Common.model e) (q.upper.eval Common.model e) ↔
      Subtype (p.eval e).lower (q.eval e).upper := by
  cases d : p.side <;> cases f : q.side <;>
    simp [TermObservation.lower,TermObservation.upper,TermObservation.eval,
      Observation.lower,Observation.upper,d,f]

private theorem compiled_exact (qs : List (TermObservation α)) (e : α → Computation) :
    (compiled (s := s) qs).Holds e ↔ admissible (qs.map (fun o => o.eval e)) := by
  unfold compiled admissible
  simp only [Formula.Holds,conj_exact,List.forall_mem_map]
  constructor
  · rintro ⟨gotRows,gotTypes⟩
    refine ⟨fun o member => (rows_eval o e).mp (gotRows o member),?_⟩
    intro p pm q qm
    exact (ends_eval p q e).mp (gotTypes _ (List.mem_flatMap.mpr ⟨p,pm,List.mem_map.mpr ⟨q,qm,rfl⟩⟩))
  · rintro ⟨gotRows,gotTypes⟩
    refine ⟨fun o member => (rows_eval o e).mpr (gotRows o member),?_⟩
    intro f found
    obtain ⟨p,pm,qfound⟩ := List.mem_flatMap.mp found
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp qfound
    exact (ends_eval p q e).mpr (gotTypes p pm q qm)

theorem packet_exact (qs : List (TermObservation α)) (e : α → Computation) :
    (compiled (s := s) qs).Holds e ↔ (original (s := s) qs).Holds e :=
  (compiled_exact qs e).trans ((all_exact _).symm.trans
    ((exists_congr fun _ => by simp only [List.forall_mem_map]).trans (original_exact qs e).symm))

end Yulang.I143.C680.SharedSandwich
