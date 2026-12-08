import Yulang.I144ActualResumeContractC695
import Yulang.I144FamilyFrontC693

namespace Yulang.I144.C695.FamilyHandoff
open C690.Fragment (Program F test)
open C690.Interface (Outcome Residual Typed)
open C693.GenericFamily (Slot Root compile fromFamily scheme plan_exact)
open Yulang.I143.C689

def start (i : SymbolicEntry.Input n) : Outcome (Program.family (s := s) i) :=
  C690.EntryPoint.begin (.family i)

def receipt (i : SymbolicEntry.Input n) (r : Residual (Program.family (s := s) i))
    (p : Root i) : Receipt (Program.family (s := s) i) :=
  ⟨r,scheme i p,fun v out =>
    (C690.Rejection.deferred_models r v out).trans (plan_exact i p v out)⟩

def resume (i : SymbolicEntry.Input n) (old : Outcome (Program.family (s := s) i)) :
    View (Program.family (s := s) i) :=
  match old with
  | .deferred r =>
    if test (Program.family (s := s) i) then
      match compile ([] : List (Slot (fromFamily i.table) 1 Unit)) i.ast with
      | none => .kept old
      | some p => .resumed (receipt i r p)
    else .kept old
  | _ => .kept old

def run (i : SymbolicEntry.Input n) : View (Program.family (s := s) i) := resume i (start i)

def Joined : (i : Program s n) → View i
  | .ground i => C695.run (.ground i)
  | .family i => run i

def FixedFamily : Prop :=
  ∀ {s n} (i : SymbolicEntry.Input n), F (Program.family (s := s) i) →
    ∃ r : Receipt (Program.family (s := s) i),
      run i = .resumed r ∧ start i = .deferred r.before ∧
      ∀ v out, Typed (Program.family (s := s) i) v out ↔ r.plan.Up v out

def FixedJoinedRejection : Prop :=
  ∀ {s n} (i : Program s n), (Joined i).rejects = true → ∀ v out, ¬ Typed i v out

end Yulang.I144.C695.FamilyHandoff
