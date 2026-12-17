import Yulang.GraphReplay

/-!
Read every tested cut on a path as a signed inward crossing, including
intermediate cuts and branches that bypass the local observer. This is
the raw request test at a static row. An outward transition or a packet
with outstanding credit needs the separate signed callback semantics.
-/
namespace Yulang.SignedProjection
open Directed OperationalTyping ReturnedVisibility
open ExitTable (Contracts Last Permitted)
open PropagationReplay (Stamp)
open ProjectedFlow (Pass View)
open SchemeRow (Key)
open VisitIndex (RawReach)

variable {n : Nat} (coord : Nat → Fin n)

def mask (c : Contracts) (fallback : Bool) (i : Nat) : Permission Key :=
  fun k => ExitTable.grant c k.1 fallback i

def Admits (c : Contracts) (i : Nat) (k : Key) (os : List Nat) : Prop :=
  let owners := os.map fun j => (j, mask c false j)
  Capturable [k] (UnifiedInference.SignedHandler.cross
    (inward coord ((i, mask c (!os.isEmpty) i) :: owners)) (raw k))

theorem admits_iff (c : Contracts) (i : Nat) (k : Key) (os : List Nat) :
    Admits coord c i k os ↔ Permitted c i k.1 os := by
  unfold Admits
  dsimp only
  rw [← RustVisibility.bypass_all]
  simp [RustVisibility.bypass, RustVisibility.Guard.eval, mask, observe, Permitted,
    List.all_eq_true, ExitTable.grant_iff]

/-- Only the last successful write at this row is active. -/
def Visible (p : Pass) (t : Stamp) : Prop :=
  t ∉ p.handled ∧ ∀ ts os, Last p.writes t.1 ts os → Admits coord p.contracts t.1 t.2 os

/-- Conversions are used by concrete propagation. A subtraction probe follows
the original key throughout, even if there is also a conversion edge. -/
def Step (p : Pass) (convert : Bool) (t u : Stamp) : Prop :=
  (Visible coord p t ∧
    ((u.1 ∈ BoundaryCut.row p.next t.1 ∧ u.2 = t.2) ∨
      (convert = true ∧ p.conversions.lookup t = some u))) ∨
  (t ∉ p.handled ∧ ∃ ts os, Last p.writes t.1 ts os ∧
    ¬Admits coord p.contracts t.1 t.2 os ∧ u.1 ∈ ts ∧ u.2 = t.2)

def Emits (p : Pass) (convert : Bool) (seeds : List Stamp) (t : Stamp) : Prop :=
  RawReach seeds (Step coord p convert) t ∧ Visible coord p t

variable {p : Pass} {b : GraphReplay.Boundaries} {views : List View} {v : View}
local notation "OK" => GraphReplay.check p b views = true

theorem concrete (h : OK) (mem : v ∈ views) (k : Key) :
    k ∈ v.ops ↔ Emits coord p true p.seeds (v.row, k) := by
  have adj := (ProjectedFlow.pass_of_check (GraphReplay.boundary_of_check h).2.2).1
  have equal : Step coord p true =
      PropagationReplay.Edge p.incoming p.handled p.conversions p.writes p.contracts := by
    funext t u
    apply propext
    simp only [Step, Visible, admits_iff, adj, PropagationReplay.Edge,
      PropagationReplay.Exposed, true_and, ← and_assoc, exists_and_right]
  rw [(GraphReplay.projection h mem).1, Emits, equal]
  simp only [ProjectedFlow.Emits, ProjectedFlow.Reached, Visible, admits_iff,
    PropagationReplay.Exposed]

private theorem final_table (h : OK) : ExitTable.check p.writes p.cells = true := by
  have valid := (GraphReplay.boundary_of_check h).2.2
  simp only [ProjectedFlow.check, ProjectedFlow.verifyPass, PropagationReplay.check,
    Bool.and_eq_true] at valid
  exact valid.1.2.1.1.1.1

theorem probe_iff (h : OK) (i j : Nat) (k : Key) :
    RemovedKeys.Reaches i j p.next p.handled p.cells p.contracts k ↔
      Emits coord p false [(i,k)] (j,k) := by
  have cells := final_table h
  let E := RemovedKeys.Edge p.next p.handled p.cells p.contracts k
  have step (s t : Stamp) (hs : s.2 = k) :
      Step coord p false s t ↔ E s.1 t.1 ∧ t.2 = k := by
    obtain ⟨s, _⟩ := s
    change _ = k at hs
    subst k
    simp only [Step, Visible, admits_iff, E, RemovedKeys.Edge, RemovedKeys.Visible,
      ExitTable.lookup_of_check cells, Bool.false_eq_true, false_and, or_false]
    grind
  have reach (t : Stamp) : RawReach [(i,k)] (Step coord p false) t ↔
      RemovedKeys.Path E i t.1 ∧ t.2 = k := by
    constructor
    · intro path
      induction path with
      | seed mem =>
        cases List.mem_singleton.mp mem
        exact ⟨.start, rfl⟩
      | step _ followed ih =>
        obtain ⟨edge, eq⟩ := (step _ _ ih.2).mp followed
        exact ⟨.step ih.1 edge, eq⟩
    · obtain ⟨t, kt⟩ := t
      rintro ⟨path, (rfl : kt = k)⟩
      change RemovedKeys.Path E i t at path
      induction path with
      | start => exact .seed (by simp)
      | step _ e ih => exact .step ih ((step _ _ rfl).mpr ⟨e, rfl⟩)
  simp only [Emits, reach, and_true, RemovedKeys.Reaches, E, Visible, RemovedKeys.Visible,
    admits_iff, ExitTable.lookup_of_check cells]

/-- Removing an operation from an open call origin coincides with failure
to reach the result visibly along any fixed-key path. Forwarded atoms
do not remove even eligible keys. -/
theorem subtraction (h : OK) (mem : v ∈ views) {i f walk probes ks}
    (ret : (i, f, walk, probes, ks) ∈ v.returns) (k : Key) :
    k ∈ ks ↔ f = false ∧ RemovedKeys.Eligible i p.handled p.contracts k ∧
      ¬Emits coord p false [(i,k)] (v.row,k) := by
  rw [(GraphReplay.projection h mem).2.2 _ _ _ _ _ ret, ProjectedFlow.Erased, probe_iff coord h]

end Yulang.SignedProjection
