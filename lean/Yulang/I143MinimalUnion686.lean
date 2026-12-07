import Yulang.I143SchemeKeyBoundary686

namespace Yulang.I143.C686.MinimalUnion
open Common (Ty Row rowLe rowEmpty)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E O probe_eq)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauses (Atom All)
open CommonEffectPackedClauses (compile_exact compile_reflects Models typeAtoms)
open DisjointRows (Disjoint)

def source : TyTerm (Fin 2) := .arrow (.base .unit) .empty (.base .bool) .empty
def appendage (slot : Fin 2) : TyTerm (Fin 2) := .arrow (.base .unit) (.var slot) (.base .bool) .empty
def target : TyTerm (Fin 2) := .union (appendage 0) (appendage 1)
def fixture : List (Atom 0 (Fin 2)) := [.tyLe source target]

theorem finite_exact (A B : Row) (arg out : T) (r : Nat) :
    ProducerLeAt rowLe r (.arrow arg rowEmpty out rowEmpty)
      (.union (.arrow arg A out rowEmpty) (.arrow arg B out rowEmpty)) ↔ Disjoint A B := by
  constructor
  · intro cmp z h
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    let s := RowObservation.singleton z
    have aa : ProbeAt rowLe r e (.arrow arg A out rowEmpty : T) (.arrowInputRow s) := by
      rw [probe_eq]
      exact fun p s => s.symm ▸ h.1
    have bb : ProbeAt rowLe r e (.arrow arg B out rowEmpty : T) (.arrowInputRow s) := by
      rw [probe_eq]
      exact fun p s => s.symm ▸ h.2
    have tests := (CommonFinite.probeAt_union _ _ _ _).mpr ⟨aa,bb⟩
    have wrong := (producerLeAt_iff_probe _ _ _).mp cmp e (.arrowInputRow s) tests
    rw [probe_eq] at wrong
    exact wrong z rfl
  · intro disjoint
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    rw [CommonFinite.probeAt_union] at h
    rcases h with ⟨one,two⟩
    rw [probe_eq] at one two ⊢
    cases o <;> try exact one
    case arrowInputRow wanted =>
      intro z hit
      exact disjoint z ⟨one z hit,two z hit⟩

theorem actual_atom (env : Fin 2 → Computation) :
    Common.Subtype (source.eval Common.model env) (target.eval Common.model env) ↔
      Disjoint (env 0).2 (env 1).2 := by
  constructor
  · intro h
    exact (finite_exact (env 0).2 (env 1).2 .bottom .bottom 0).mp (h 0 0)
  · intro good d r
    cases d with
    | zero => exact (finite_exact _ _ .bottom .bottom r).mpr good
    | succ d => exact (finite_exact _ _ (.base .unit) (.base .bool) r).mpr good

theorem all_exact (env : Fin 2 → Computation) :
    All env fixture ↔ Disjoint (env 0).2 (env 1).2 := by
  exact (show All env fixture ↔
    Common.Subtype (source.eval Common.model env) (target.eval Common.model env) by
    simp [fixture,All,Atom.Holds]).trans (actual_atom env)

theorem models_exact (r : Fin 2 → Row) :
    (∃ v, Models fixture r v) ↔ Disjoint (r 0) (r 1) := by
  constructor
  · rintro ⟨v,m⟩
    exact (all_exact _).mp (compile_reflects fixture r v m)
  · intro disjoint
    let env : Fin 2 → Computation := fun i => (.top,r i)
    have original : All env fixture := (all_exact env).mpr disjoint
    obtain ⟨v,m,_⟩ := (compile_exact fixture env).mp original
    exact ⟨v,m⟩

theorem lower_accepted : PresenceGeneratedChildGrammar.lower source = true := rfl
theorem each_upper_accepted (j : Fin 2) : PresenceGeneratedChildGrammar.upper (appendage j) = true := rfl
theorem union_upper_rejected : PresenceGeneratedChildGrammar.upper target = false := rfl
theorem width_clear : PresenceGeneratedWidth.WidthAtoms (typeAtoms fixture) := by
  intro f t inList a tail
  simp [fixture,typeAtoms] at inList
  obtain ⟨rfl,rfl⟩ := inList
  contradiction

theorem no_simple_gate_widening :
    ¬ (PresenceGeneratedChildGrammar.GoodAtoms (typeAtoms fixture) ∧
        PresenceGeneratedWidth.WidthAtoms (typeAtoms fixture)) :=
  PackedRowFixture.no_gate_for fixture models_exact

end Yulang.I143.C686.MinimalUnion
