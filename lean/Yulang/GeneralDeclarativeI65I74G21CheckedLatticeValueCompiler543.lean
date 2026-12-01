import Yulang.GeneralDeclarativeI65I74G21CheckedStructuredValueCompiler543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom All)

theorem original_left_value_union_is_exactly_both_directions_to_the_target543
    (a b c : TyTerm Nat) (m : AuthoredAssignment541) :
    holdsOriginalAtom543 (.tyLe (.union a b) c) m ↔
      holdsOriginalAtom543 (.tyLe a c) m ∧ holdsOriginalAtom543 (.tyLe b c) m := by
  exact CommonNominalFullCarrier.common_union_is_join _ _ _

theorem original_right_value_intersection_is_exactly_both_directions_from_the_source543
    (a b c : TyTerm Nat) (m : AuthoredAssignment541) :
    holdsOriginalAtom543 (.tyLe a (.inter b c)) m ↔
      holdsOriginalAtom543 (.tyLe a b) m ∧ holdsOriginalAtom543 (.tyLe a c) m := by
  exact CommonNominalFullCarrier.common_inter_is_meet _ _ _

/-- Only eliminations with conjunctive semantics are used.
    Right join and left meet do not get a fabricated split. -/
def compileLatticeValueAtom543 : (fuel : Nat) → (a b : TyTerm Nat) →
    Option (CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a b)))
  | fuel,a,b =>
    if same : verifiedLiteralTypeTautology543 a b = true then
      some (checkedPacketTransport543
        (fun m => iff_true_intro (every_erased_value_atom_is_a_verified_theorem_of_the_original_model543 same m))
        checkedEmptyPacket543)
    else
      match fuel, a,b with
      | 0, a,b => checkedFallbackValueAtom543 a b
      | f+1,.union a b,c => do
        let x ← compileLatticeValueAtom543 f a c
        let y ← compileLatticeValueAtom543 f b c
        pure (checkedPacketTransport543 (original_left_value_union_is_exactly_both_directions_to_the_target543 a b c)
          (checkedAndStructuredPackets543 x y))
      | f+1,a,.inter b c => do
        let x ← compileLatticeValueAtom543 f a b
        let y ← compileLatticeValueAtom543 f a c
        pure (checkedPacketTransport543 (original_right_value_intersection_is_exactly_both_directions_from_the_source543 a b c)
          (checkedAndStructuredPackets543 x y))
      | f+1,.arrow a ra b rb,.arrow a' ra' b' rb' => do
        let l ← compileLatticeValueAtom543 f a' a
        let r ← compileLatticeValueAtom543 f b b'
        pure (checkedStructuredArrowPacket543 a b a' b' ra rb ra' rb' l r)
      | f+1,.pair a b,.pair a' b' => do
        let l ← compileLatticeValueAtom543 f a a'
        let r ← compileLatticeValueAtom543 f b b'
        pure (checkedStructuredPairPacket543 a b a' b' l r)
      | _+1,a,b => checkedFallbackValueAtom543 a b

def latticeValueDepth543 : TyTerm Nat → Nat
  | .arrow a _ b _ | .pair a b | .union a b | .inter a b =>
      1 + max (latticeValueDepth543 a) (latticeValueDepth543 b)
  | _ => 0

def compileOneLatticeAtom543 (atom : Atom Nat) : Option (CheckedStructuredPacket543 (holdsOriginalAtom543 atom)) :=
  match atom with
  | .rowLe a b => some (checkedOriginalRowAtom543 a b)
  | .tyLe a b => compileLatticeValueAtom543 (latticeValueDepth543 a + latticeValueDepth543 b + 1) a b

private theorem allLatticeCons543 (m : AuthoredAssignment541) (a : Atom Nat) (as : List (Atom Nat)) :
    All CommonNominalFullCarrier.model m (a::as) ↔
    holdsOriginalAtom543 a m ∧ All CommonNominalFullCarrier.model m as := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _),fun v mem => h v (List.Mem.tail _ mem)⟩
  · rintro ⟨a₀,t⟩ v mem
    rcases List.mem_cons.mp mem with rfl | next
    · exact a₀
    · exact t v next

def compileLatticeAtomList543 : (atoms : List (Atom Nat)) →
    Option (CheckedStructuredPacket543 (fun m => All CommonNominalFullCarrier.model m atoms))
  | [] => some (checkedPacketTransport543 (fun m => by simp [All]) checkedEmptyPacket543)
  | a::as => do
    let head ← compileOneLatticeAtom543 a
    let tail ← compileLatticeAtomList543 as
    pure (checkedPacketTransport543 (fun m => allLatticeCons543 m a as)
      (checkedAndStructuredPackets543 head tail))

def readCheckedLatticeAtomList543 (atoms : List (Atom Nat)) : Option StructuredClauseData543 :=
  (compileLatticeAtomList543 atoms).map (fun p => p.data)

theorem every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543
    {atoms : List (Atom Nat)} {rows : List UnionRowConstraint541} {val : List (Atom Nat)}
    (checked : readCheckedLatticeAtomList543 atoms = some (rows,val)) :
    (∀ m, All CommonNominalFullCarrier.model m atoms ↔
      All CommonNominalFullCarrier.model m val ∧ ModelsActualUnionSlice541 rows m) ∧
    (∀ a ∈ val, retainedIndependentValueAtom543 a) := by
  obtain ⟨trusted,_,dataEq⟩ := Option.map_eq_some_iff.mp checked
  have same : trusted.data = (rows,val) := dataEq
  refine ⟨fun m => ?_,?_⟩
  · simpa only [same,structuredPacketMeaning543] using trusted.exact m
  · intro a ha
    exact trusted.kept a (by simpa only [same] using ha)

end Yulang.G21OriginalKind535
