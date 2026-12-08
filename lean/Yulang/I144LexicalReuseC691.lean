import Yulang.I144LexicalGroundC691

/-! Next-entry building block. A pending operation-free family input may
reuse exactly the ordinary ground entry. All effectful symbolic returns
from the frozen outer entry pass through as they were. -/
namespace Yulang.I144.C691.Lexical
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689

def reindex (i : SymbolicEntry.Input n) (proof : quiet i.ast = true)
    (a : Scheme (Program.ground (n := n) (emptyTable i))) :
    Scheme (Program.family (s := s) i) :=
  ⟨fun _ => a.Params (),fun _ p => a.instantiate () p,
    fun v p => (same_typed i proof v _).mpr (a.sound () p)⟩

def promote (i : SymbolicEntry.Input n) (proof : quiet i.ast = true) :
    Outcome (Program.ground (n := n) (emptyTable i)) → Outcome (Program.family (s := s) i)
  | .returned xs => .returned (xs.map (reindex i proof))
  | .rejected no => .rejected (fun v out h => no () out ((same_typed i proof v out).mp h))
  | .deferred _ => original (.family i)

def resumeQuiet (i : SymbolicEntry.Input n) (before : Outcome (Program.family (s := s) i)) :
    Outcome (Program.family (s := s) i) :=
  match before with
  | .deferred _ =>
    if proof : quiet i.ast = true then
      promote i proof (run (Program.ground (n := n) (emptyTable i)))
    else before
  | _ => before

def candidate (i : Program s n) : Outcome i :=
  if test i then
    match i with
    | .ground q => ground q
    | .family i => resumeQuiet i (run (.family i))
  else original i

theorem promote_image (i : SymbolicEntry.Input n) (proof : quiet i.ast = true)
    (grounded : Outcome (Program.ground (n := n) (emptyTable i))) (v : Fin n → Common.Ty) (out : Computation) :
    (∃ a ∈ (promote (s := s) i proof grounded).results, a.Up v out) ↔
      ∃ a ∈ grounded.results, a.Up () out := by
  cases grounded with
  | returned xs =>
    change (∃ a ∈ xs.map (reindex (s := s) i proof), a.Up v out) ↔ _
    constructor
    · rintro ⟨a,mem,h⟩
      obtain ⟨b,hit,rfl⟩ := List.mem_map.mp mem
      exact ⟨b,hit,h⟩
    · rintro ⟨b,hit,h⟩
      exact ⟨reindex i proof b,List.mem_map.mpr ⟨b,hit,rfl⟩,h⟩
  | rejected _ => simp [promote,Outcome.results]
  | deferred _ => simp [promote,Outcome.results,original]

theorem pending_promotes (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (quietSource : quiet i.ast = true) (p : Pending (Program.family (s := s) i))
    (h : run (Program.family (s := s) i) = .deferred p) :
    candidate (Program.family (s := s) i) = promote i quietSource (run (.ground (emptyTable i))) := by
  change test (Program.family (s := s) i) = true at inside
  simp [candidate,inside,h,resumeQuiet,quietSource]

theorem preserves_symbolic (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (p : C690.ResidualComposition.Packet i.table i.ast)
    (h : run (Program.family (s := s) i) = .symbolic i p) :
    candidate (Program.family (s := s) i) = .symbolic i p := by
  change test (Program.family (s := s) i) = true at inside
  simp [candidate,inside,h,resumeQuiet]

theorem inherited_exact (i : SymbolicEntry.Input n) (proof : quiet i.ast = true)
    (fromGround : ∀ out, Typed (Program.ground (n := n) (emptyTable i)) () out ↔
      ∃ a ∈ (run (Program.ground (n := n) (emptyTable i))).results, a.Up () out)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (promote (s := s) i proof (run (Program.ground (n := n) (emptyTable i)))).results, a.Up v out :=
  (same_typed i proof v out).trans ((fromGround out).trans (promote_image i proof _ v out).symm)

end Yulang.I144.C691.Lexical
