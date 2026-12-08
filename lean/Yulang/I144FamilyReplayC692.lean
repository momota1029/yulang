import Yulang.I144FamilyResidualC692

/-! A single generic residual fallback for admitted symbolic source.
Its finite valuation replay uses the existing certified clause solver.
It may return actual alternatives, an empty valuation, or the same
symbolic residual still pending. It never toggles global rejection. -/
namespace Yulang.I144.C692.FamilyReplay
open C691
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open C690.GroundClosure (Closed close)
open FamilyResidual (Packet semanticValuation specialize specialized_exact)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp extend TyTerm)
open Yulang.I141.C675 (Alternative)
open Yulang.I143.C689
open Yulang.I143.C687

inductive Outcome : Program s n → Type 1 where
  | inherited {i : Program s n} : Escape.Outcome i → Outcome i
  | residual (i : SymbolicEntry.Input n) : Packet i → Outcome (Program.family i)

def resume (i : SymbolicEntry.Input n) (before : Escape.Outcome (Program.family (s := s) i)) :
    Outcome (Program.family (s := s) i) :=
  match before with
  | .inherited (.inherited (.before (.before (.inherited (.deferred _))))) => .residual i (FamilyResidual.packet i)
  | _ => .inherited before

def candidate (i : Program s n) : Outcome i :=
  if test i then match i with
    | .ground raw => .inherited (Escape.candidate (.ground raw))
    | .family x => resume x (Escape.candidate (.family x))
  else .inherited (Escape.candidate i)

variable {i : SymbolicEntry.Input n}

inductive View {s : Nat} (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) where
  | inherited (old : Escape.Outcome (Program.family (s := s) i))
  | pending (p : Packet i)
  | emptyHere (no : ∀ out, ¬ Typed (Program.family (s := s) i) (semanticValuation v) out)
  | checked (p : Packet i) (ret : Closed (specialize p v)) (has : ret.alternatives ≠ [])

def View.label : View (s := s) i v → String
  | .inherited _ => "inherited"
  | .pending _ => "model pending"
  | .emptyHere _ => "empty here"
  | .checked _ _ _ => "checked"

def View.alternatives : View (s := s) i v → List (Alternative 1)
  | .checked _ cs _ => cs.alternatives
  | _ => []

def replayPacket (p : Packet i) (v : Fin n → TyTerm Empty) : View (s := s) i v :=
  match close (specialize p v) with
  | none => .pending p
  | some solved =>
    if empty : solved.alternatives = [] then
      .emptyHere (fun out typed => C690.GroundClosure.empty _ solved empty out ((specialized_exact p v out).mpr typed))
    else .checked p solved empty

def replay (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) :
    Outcome (Program.family (s := s) i) → View (s := s) i v
  | .inherited prev => .inherited prev
  | .residual _ p => replayPacket p v

theorem closed_image (p : Packet i) (v : Fin n → TyTerm Empty)
    (result : Closed (specialize p v)) (out : Computation) :
    Typed (Program.family (s := s) i) (semanticValuation v) out ↔
      ∃ a ∈ result.alternatives, ∃ rows vals, Comp.le Common.model (a.instantiate rows vals) out := by
  constructor
  · intro t
    obtain ⟨a,member,rows,vals,eq⟩ := result.completeness _ ((specialized_exact p v out).mpr t)
    exact ⟨a,member,rows,vals,⟨eq.1.1,eq.2.1⟩⟩
  · rintro ⟨a,ma,rows,vals,above⟩
    exact Subsumption.typing ((specialized_exact (s := s) p v _).mp (result.sound a ma rows vals)) above

theorem actual_checked (p : Packet i) (v : Fin n → TyTerm Empty) (result : Closed (specialize p v))
    (computed : close (specialize p v) = some result) (has : result.alternatives ≠ [])
    (out : Computation) :
    Typed (Program.family (s := s) i) (semanticValuation v) out ↔
      ∃ a ∈ (replayPacket (s := s) p v).alternatives, ∃ r w, Comp.le Common.model (a.instantiate r w) out := by
  simp only [replayPacket,computed,dite_eq_right has,View.alternatives]
  exact closed_image p v result out

theorem unavailable_preserves (p : Packet i) (v : Fin n → TyTerm Empty)
    (unknown : close (specialize p v) = none) :
    replayPacket (s := s) p v = .pending p := by simp [replayPacket,unknown]

theorem realized_pending_model (i : SymbolicEntry.Input n) (p : Packet i)
    (actual : candidate (Program.family (s := s) i) = .residual i p)
    (v : Fin n → Common.Ty) (out : Computation) :
    ∃ q : Packet i, candidate (Program.family (s := s) i) = .residual i q ∧
      ((q.formula.Holds (FamilyResidual.assignment v out)) ↔ Typed (Program.family (s := s) i) v out) :=
  ⟨p,actual,p.exact v out⟩

end Yulang.I144.C692.FamilyReplay
