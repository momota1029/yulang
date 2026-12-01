import Yulang.GeneralDeclarativeI65I74G21StructuredValueAtomSemantics543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom All)

abbrev StructuredClauseData543 := List UnionRowConstraint541 × List (Atom Nat)

def structuredPacketMeaning543 (d : StructuredClauseData543) (m : AuthoredAssignment541) : Prop :=
  All CommonNominalFullCarrier.model m d.2 ∧ ModelsActualUnionSlice541 d.1 m

def holdsOriginalAtom543 (a : Atom Nat) (m : AuthoredAssignment541) : Prop :=
  a.Holds CommonNominalFullCarrier.model m

structure CheckedStructuredPacket543 (predicate : AuthoredAssignment541 → Prop) where
  data : StructuredClauseData543
  exact : ∀ m, predicate m ↔ structuredPacketMeaning543 data m
  kept : ∀ atom ∈ data.2, retainedIndependentValueAtom543 atom

def checkedEmptyPacket543 : CheckedStructuredPacket543 (fun _ => True) where
  data := ([],[])
  exact := fun _ => by simp [structuredPacketMeaning543,All,ModelsActualUnionSlice541]
  kept := fun _ bad => by cases bad

def checkedPacketTransport543 {p q : AuthoredAssignment541 → Prop}
    (h : ∀ m, p m ↔ q m) (pack : CheckedStructuredPacket543 q) : CheckedStructuredPacket543 p :=
  ⟨pack.data,fun m => (h m).trans (pack.exact m),pack.kept⟩

private theorem allAppendStructured543 (a b : List (Atom Nat)) (m : AuthoredAssignment541) :
    All CommonNominalFullCarrier.model m (a ++ b) ↔
    All CommonNominalFullCarrier.model m a ∧ All CommonNominalFullCarrier.model m b := by
  constructor
  · intro h
    exact ⟨fun x hm => h x (List.mem_append_left _ hm),fun x hm => h x (List.mem_append_right _ hm)⟩
  · rintro ⟨l,r⟩ x hm
    exact (List.mem_append.mp hm).elim (l x) (r x)

private theorem rowAppendStructured543 (a b : List UnionRowConstraint541) (m : AuthoredAssignment541) :
    ModelsActualUnionSlice541 (a ++ b) m ↔
      ModelsActualUnionSlice541 a m ∧ ModelsActualUnionSlice541 b m := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨l,r⟩ x hx
    exact (List.mem_append.mp hx).elim (l x) (r x)

def checkedAndStructuredPackets543 {p q : AuthoredAssignment541 → Prop}
    (a : CheckedStructuredPacket543 p) (b : CheckedStructuredPacket543 q) :
    CheckedStructuredPacket543 (fun m => p m ∧ q m) where
  data := (a.data.1 ++ b.data.1,a.data.2 ++ b.data.2)
  exact := fun m => by
    rw [a.exact m,b.exact m]
    unfold structuredPacketMeaning543
    rw [allAppendStructured543, rowAppendStructured543]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  kept := fun atom mem => (List.mem_append.mp mem).elim (a.kept atom) (b.kept atom)

def checkedOriginalRowAtom543 (a b : RowTerm Nat) :
    CheckedStructuredPacket543 (holdsOriginalAtom543 (.rowLe a b)) where
  data := ([(a,b)],[])
  exact := fun m => by
    constructor
    · intro yes
      refine ⟨(by intro _ no; cases no),?_⟩
      intro pair member
      obtain rfl := List.mem_singleton.mp member
      exact yes
    · intro got
      exact got.2 _ (List.Mem.head _)
  kept := fun _ bad => by cases bad

def checkedRetainedValueAtom543 (a b : TyTerm Nat) (allowed : retainedIndependentValueAtom543 (.tyLe a b)) :
    CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a b)) where
  data := ([],[.tyLe a b])
  exact := fun m => by
    constructor
    · intro yes
      refine ⟨?_,by intro _ no; cases no⟩
      intro atom found
      obtain rfl := List.mem_singleton.mp found
      exact yes
    · intro got
      exact got.1 _ (List.Mem.head _)
  kept := fun atom found => by
    obtain rfl := List.mem_singleton.mp found
    exact allowed

def checkedFallbackValueAtom543 (a b : TyTerm Nat) :
    Option (CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a b))) :=
  if ok : (valueHasNoWrittenRowVariables543 a && valueHasNoWrittenRowVariables543 b) = true then
    some (checkedRetainedValueAtom543 a b (by
      simpa only [retainedIndependentValueAtom543,Bool.and_eq_true] using ok))
  else none

def checkedStructuredArrowPacket543 (a b a' b' : TyTerm Nat) (ra rb ra' rb' : RowTerm Nat)
    (input : CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a' a)))
    (output : CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe b b'))) :
    CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe (.arrow a ra b rb) (.arrow a' ra' b' rb'))) :=
  checkedPacketTransport543 (fun m => an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
    m a b a' b' ra rb ra' rb')
    (checkedAndStructuredPackets543 input
      (checkedAndStructuredPackets543 (checkedOriginalRowAtom543 ra' ra)
        (checkedAndStructuredPackets543 output (checkedOriginalRowAtom543 rb rb'))))

def checkedStructuredPairPacket543 (a b a' b' : TyTerm Nat)
    (left : CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a a')))
    (right : CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe b b'))) :
    CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe (.pair a b) (.pair a' b'))) :=
  checkedPacketTransport543 (fun m => an_original_pair_inclusion_decomposes_with_two_actual_covariant_values543 m a b a' b')
    (checkedAndStructuredPackets543 left right)

/-- Exact whenever it returns a packet. Zero budget never assumes a
row-dependent atom is harmless. Certificates are proof fields, not runtime inputs. -/
def compileStructuredValueAtom543 : (fuel : Nat) → (a b : TyTerm Nat) →
    Option (CheckedStructuredPacket543 (holdsOriginalAtom543 (.tyLe a b)))
  | fuel,a,b =>
    if same : verifiedLiteralTypeTautology543 a b = true then
      some (checkedPacketTransport543
        (fun m => iff_true_intro (every_erased_value_atom_is_a_verified_theorem_of_the_original_model543 same m))
        checkedEmptyPacket543)
    else
      match fuel, a,b with
      | 0, a,b => checkedFallbackValueAtom543 a b
      | f+1,.arrow a ra b rb,.arrow a' ra' b' rb' => do
        let l ← compileStructuredValueAtom543 f a' a
        let r ← compileStructuredValueAtom543 f b b'
        pure (checkedStructuredArrowPacket543 a b a' b' ra rb ra' rb' l r)
      | f+1,.pair a b,.pair a' b' => do
        let l ← compileStructuredValueAtom543 f a a'
        let r ← compileStructuredValueAtom543 f b b'
        pure (checkedStructuredPairPacket543 a b a' b' l r)
      | _+1,a,b => checkedFallbackValueAtom543 a b

def structuredValueDepth543 : TyTerm Nat → Nat
  | .arrow a _ b _ | .pair a b => 1 + max (structuredValueDepth543 a) (structuredValueDepth543 b)
  | _ => 0

def compileOneStructuredAtom543 (atom : Atom Nat) : Option (CheckedStructuredPacket543 (holdsOriginalAtom543 atom)) :=
  match atom with
  | .rowLe a b => some (checkedOriginalRowAtom543 a b)
  | .tyLe a b => compileStructuredValueAtom543 (max (structuredValueDepth543 a) (structuredValueDepth543 b) + 1) a b

private theorem allStructuredCons543 (m : AuthoredAssignment541) (a : Atom Nat) (as : List (Atom Nat)) :
    All CommonNominalFullCarrier.model m (a::as) ↔
    holdsOriginalAtom543 a m ∧ All CommonNominalFullCarrier.model m as := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _),fun v mem => h v (List.Mem.tail _ mem)⟩
  · rintro ⟨a₀,t⟩ v mem
    rcases List.mem_cons.mp mem with rfl | next
    · exact a₀
    · exact t v next

def compileStructuredAtomList543 : (atoms : List (Atom Nat)) →
    Option (CheckedStructuredPacket543 (fun m => All CommonNominalFullCarrier.model m atoms))
  | [] => some (checkedPacketTransport543 (fun m => by simp [All]) checkedEmptyPacket543)
  | a::as => do
    let head ← compileOneStructuredAtom543 a
    let tail ← compileStructuredAtomList543 as
    pure (checkedPacketTransport543 (fun m => allStructuredCons543 m a as)
      (checkedAndStructuredPackets543 head tail))

def readCheckedStructuredAtomList543 (atoms : List (Atom Nat)) : Option StructuredClauseData543 :=
  (compileStructuredAtomList543 atoms).map (fun p => p.data)

theorem every_checked_structural_split_is_semantically_exact_and_keeps_only_independent_atoms543
    {atoms : List (Atom Nat)} {rows : List UnionRowConstraint541} {val : List (Atom Nat)}
    (checked : readCheckedStructuredAtomList543 atoms = some (rows,val)) :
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
