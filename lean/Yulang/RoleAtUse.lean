import Yulang.ClosedReceivers
import Yulang.ReceiverIndex
import Yulang.MethodResolution

/-! Move a role request before the receiver probe. These results require
independent evidence for excluding higher-priority members. The results
do not infer an implementation from the result of its own method. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RoleAtUse
open Receivers Roles
open MethodResolution (Reference Scope UniqueRole unknown unknown_role_iff)

/-- Once the receiver is closed, substitution in the rest of the
component cannot change the list of matching unary implementations.
This includes missing and overlapping entries. -/
theorem closed (nodes : List Node) {t : Table} (built : build nodes = some t)
    (c : Cell) (member : c ∈ t) (fixed : c.closed = true)
    (xs : List Impl) (role : Nat) (σ : Subst) :
    ReceiverIndex.lookup (ReceiverIndex.compile xs) ⟨role, [c.term]⟩ =
      Roles.candidates xs ((Goal.mk role [c.term]).subst σ) := by
  rw [ReceiverIndex.exact_candidates]
  simp only [Goal.subst, substArgs, build_valid nodes built c member fixed σ]

/-- A higher-priority field or inherent method, if present, wins.
For a uniform group of sites the individual inputs are kept distinct. -/
def requests {α : Type} (scope : Scope) (name : Nat)
    (prior : α → Option Reference) (sites : List α) :=
  sites.map fun site =>
    (site, match prior site with
           | some ref => Methods.Selection.unique ref
           | none => unknown scope name)

theorem uniform {α : Type} (scope : Scope) (name role decl : Nat)
    (unique : UniqueRole scope name role decl)
    (prior : α → Option Reference) (sites : List α)
    (clear : ∀ site ∈ sites, prior site = none) :
    requests scope name prior sites =
      sites.map (fun site => (site, Methods.Selection.unique (Reference.role role decl))) := by
  apply List.map_congr_left
  intro site mem
  simp only [clear site mem, (unknown_role_iff scope name role decl).mpr unique]

/-- A successful probe can extend a table of declared owners. It
cannot change a previously fixed owner or the visibility of its
declarations. This concerns field selection, not the payload types. -/
theorem declared_fields {Site Field : Type} (before after : Site → Option Nat)
    (lookup : Site → Nat → Option Field)
    (stable : ∀ s i, before s = some i → after s = some i)
    (sites : List Site) (fields : List Field)
    (ready : sites.mapM (fun s => (before s).bind (lookup s)) = some fields) :
    sites.mapM (fun s => (after s).bind (lookup s)) = some fields := by
  induction sites generalizing fields with
  | nil => exact ready
  | cons s ss ih =>
    simp only [List.mapM_cons] at ready ⊢
    cases h : before s with
    | none => simp [h] at ready
    | some i =>
      rw [stable s i h]
      rw [h] at ready
      cases e : ss.mapM (fun s => (before s).bind (lookup s)) with
      | none => simp [e] at ready
      | some tail => rw [ih tail e, ← e]; exact ready

/-- A field receiver can be available at the beginning of a wave or
    supplied by a previously selected declaration. A step certifies a
    single producer, never a choice between alternatives. -/
inductive Known {Site : Type} (seed : Site → Option Nat)
    (step : Site → Nat → Site → Option Nat) : Site → Nat → Prop where
  | initial {s i} : seed s = some i → Known seed step s i
  | field {s i t j} : Known seed step s i → step s i t = some j → Known seed step t j

/-- Any schedule built from these facts agrees with a successful solve
    respecting the initial owners and the single-producer implications.
    In particular, a cycle with no seed cannot justify its own choice. -/
theorem field_worklist {Site Field : Type} (seed chosen solved : Site → Option Nat)
    (step : Site → Nat → Site → Option Nat) (lookup : Site → Nat → Option Field)
    (initial : ∀ s i, seed s = some i → solved s = some i)
    (single : ∀ s i t j, solved s = some i → step s i t = some j → solved t = some j)
    (derived : ∀ s i, chosen s = some i → Known seed step s i)
    (sites : List Site) (fields : List Field)
    (ready : sites.mapM (fun s => (chosen s).bind (lookup s)) = some fields) :
    sites.mapM (fun s => (solved s).bind (lookup s)) = some fields := by
  apply declared_fields chosen solved lookup _ sites fields ready
  intro s i h
  have fact := derived s i h
  clear h
  induction fact with
  | initial eq => exact initial _ _ eq
  | field _ edge ih => exact single _ _ _ _ ih edge

end Yulang.UnifiedInference.QualifiedExecution.RoleAtUse
