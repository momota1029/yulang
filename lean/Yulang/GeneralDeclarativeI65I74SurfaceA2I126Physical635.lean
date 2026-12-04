import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Raw635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxHeartbeats 1500000

structure PhysicalPair635 where
  owner : Nat
  roleRow : Nat
  left : InputSite
  right : InputSite
  demandLeft : HeadSite
  demandRight : HeadSite
  deriving DecidableEq, Repr

def physicalDemands635 (f : Source2) (j : Nat) (d : Impl2) :
    Option (HeadSite × HeadSite) :=
  match headSites f j d with
  | [a,b] => some (a,b)
  | _ => none

/-- Read both demand sites in the same accepted seat. No omitted position
and no head from a different declaration can supply a graph. -/
def recoverPhysical635 (f : Source2) (w : Wire635) (j : Nat) :
    Option PhysicalPair635 := do
  let [a,b] := w.inputs | none
  let s ← w.visits.find? (fun x => x.owner == j)
  if !eligible s.visits then none else
    let .impl d ← f.rows[j]? | none
    let (hl,hr) ← physicalDemands635 f j d
    if s.visits == [comparePosition hl a,comparePosition hr b] then
      some ⟨j,s.roleRow,a,b,hl,hr⟩
    else none

/-- Independent declaration/port association for an ordinary eligible
seat. The association is positional, not inferred from a claimed graph. -/
def AuthPhysical635 (f : Source2) (l r : Shape) (j : Nat) (p : PhysicalPair635) : Prop :=
  ∃ d ri role ha hb ta tb, MultiHeadWritten f j d ri role ∧ d.heads = [ha,hb] ∧
    WrittenVisit ha l ta ∧ WrittenVisit hb r tb ∧ ta ≠ .miss ∧ tb ≠ .miss ∧
    ∃ a b, physicalDemands635 f j d = some (a,b) ∧
      p = ⟨j,ri,port f 0 l,port f 1 r,a,b⟩

inductive PortRole635 where
  | actual | demand | actualAnchor | demandAnchor
  deriving DecidableEq, Repr

inductive EndOrigin635 where
  | input (written : InputSite)
  | head (owner roleRow : Nat) (written : HeadSite)
  deriving DecidableEq, Repr

structure PhysicalKey635 where
  role : PortRole635
  position : Fin 2
  origin : EndOrigin635
  deriving DecidableEq, Repr

def PhysicalPair635.writtenActual (p : PhysicalPair635) (i : Fin 2) : InputSite :=
  if i = 0 then p.left else p.right

def PhysicalPair635.writtenDemand (p : PhysicalPair635) (i : Fin 2) : HeadSite :=
  if i = 0 then p.demandLeft else p.demandRight

def PhysicalPair635.key (p : PhysicalPair635) (r : PortRole635) (i : Fin 2) : PhysicalKey635 :=
  ⟨r,i,match r with
       | .actual | .actualAnchor => .input (p.writtenActual i)
       | .demand | .demandAnchor => .head p.owner p.roleRow (p.writtenDemand i)⟩

/-- Compact indices. Actual ports are ordered by the physical recovered
addresses. Demand occurrences and anchors retain their written order. -/
def PhysicalPair635.actualOrder (p : PhysicalPair635) (i : Fin 2) : Fin 2 :=
  if p.left.actual ≤ p.right.actual then i else if i = 0 then 1 else 0

def PhysicalPair635.slot (p : PhysicalPair635) (r : PortRole635) (i : Fin 2) : Fin 8 :=
  match r with
  | .actual => ⟨(p.actualOrder i).val, by have := (p.actualOrder i).isLt; omega⟩
  | .demand => ⟨2+i.val,by have := i.isLt; omega⟩
  | .actualAnchor => ⟨4+i.val,by have := i.isLt; omega⟩
  | .demandAnchor => ⟨6+i.val,by have := i.isLt; omega⟩

def allocation635 (p : PhysicalPair635) : List (PhysicalKey635 × Fin 8) :=
  ([.actual,.demand,.actualAnchor,.demandAnchor] : List PortRole635).flatMap fun role =>
    ([0,1] : List (Fin 2)).map fun i => (p.key role i,p.slot role i)

def physicalEdges635 (p : PhysicalPair635) : List (SourceEquality 8) :=
  ([0,1] : List (Fin 2)).flatMap fun i =>
    let span := (p.writtenActual i).bytes
    [⟨i.val,span,p.slot .actual i,p.slot .demand i,.ordinaryValue⟩,
     ⟨i.val,span,p.slot .actual i,p.slot .actualAnchor i,.ordinaryValue⟩,
     ⟨i.val,span,p.slot .demand i,p.slot .demandAnchor i,.ordinaryValue⟩]

abbrev RegularVal635 := TypeConstraintInference.Value Unit

def PhysicalMeaning635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635) : Prop :=
  ∀ i : Fin 2,
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .actual i)) (v (p.key .demand i)) ∧
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .actual i)) (v (p.key .actualAnchor i)) ∧
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .demand i)) (v (p.key .demandAnchor i))

/-- Assignment bridge: the source layout maps original addresses to the
generated slots, with no assumption that a valuation satisfies the graph. -/
def PhysicalAssignment635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635)
    (s : Fin 8 → RegularVal635) : Prop :=
  ∀ r i, s (p.slot r i) = v (p.key r i)

/-- Interpretations of recovered input shapes and demanded head patterns
come from their distinct typed source keys, not an equality receipt.
Quantification is over semantic interpretations, not a caller checker input. -/
def ShapeAnchored635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635)
    (inputMeaning : InputSite → RegularVal635)
    (demandMeaning : Nat → Nat → HeadSite → RegularVal635) : Prop :=
  ∀ i : Fin 2, v (p.key .actualAnchor i) = inputMeaning (p.writtenActual i) ∧
    v (p.key .demandAnchor i) = demandMeaning p.owner p.roleRow (p.writtenDemand i)

/-- The ordinary equations with both recovered interpretations
spelled out, rather than treating their names as four unrelated slots. -/
def RecoveredTypes635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635)
    (inputMeaning : InputSite → RegularVal635)
    (demandMeaning : Nat → Nat → HeadSite → RegularVal635) : Prop :=
  ∀ i : Fin 2,
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .actual i)) (v (p.key .demand i)) ∧
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .actual i))
      (inputMeaning (p.writtenActual i)) ∧
    RegularInferenceModel.Equivalent (fun _ _ => True) (v (p.key .demand i))
      (demandMeaning p.owner p.roleRow (p.writtenDemand i))

/-- B, on accepted original bytes: every real eligible declaration yields
its independently written physical packet, and the compact graph
preserves/exposes all source-endpoint models. No abstract slot-only
equivalence and no role selection theorem is claimed. -/
def ScopedPhysicalModelBridgeI126635 : Prop :=
  ∀ bytes q c w, check635 bytes q c w = true →
    ∀ f p x l r, CanonicalMulti bytes q f → RawAuthored635 f p x l r →
      ∀ j,
        (∀ pair, recoverPhysical635 f w j = some pair ↔ AuthPhysical635 f l r j pair) ∧
        ∀ pair, AuthPhysical635 f l r j pair →
          (∀ a i b k, pair.slot a i = pair.slot b k → a = b ∧ i = k) ∧
          (∀ v, ∃ s, PhysicalAssignment635 pair v s) ∧
          (∀ s, ∃ v, PhysicalAssignment635 pair v s) ∧
          (∀ v s, PhysicalAssignment635 pair v s →
            PhysicalMeaning635 pair v ↔
            (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s) ∧
          (∀ v s inputMeaning demandMeaning, PhysicalAssignment635 pair v s →
            ShapeAnchored635 pair v inputMeaning demandMeaning →
            RecoveredTypes635 pair v inputMeaning demandMeaning ↔
            (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s)

/-- The I-126 freeze: both independent-byte directions and the physically
located ordinary regular-model bridge are separate conjuncts. -/
def ScopedWrittenAndPhysicalI126635 : Prop :=
  ScopedWrittenOnlyMultiI126635 ∧ ScopedPhysicalModelBridgeI126635

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
