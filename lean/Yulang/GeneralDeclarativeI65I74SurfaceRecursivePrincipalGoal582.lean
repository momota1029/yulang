import Yulang.GeneralDeclarativeI65I74SurfaceS2ThirdExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576
import Yulang.RegularSchemeInference

/-! Frozen I-114 boundary. The three value nodes are an independently
specified component of the real S2 input, not a typed or elected role.
The existing nominal list wrapper and role solver are downstream. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open Yulang.RegularValueTypes (Layer Graph observe)

def retNode : Fin 3 := 0
def rhsNode : Fin 3 := 1
def itemNode : Fin 3 := 2

structure ValueComponent where
  retSlot : Nat
  rhsSlot : Nat
  itemSlot : Nat
  nextLabel : Nat
  deriving DecidableEq, Repr

def ValueComponent.physical (a : ValueComponent) (n : Fin 3) : Nat :=
  if n = retNode then a.retSlot else if n = rhsNode then a.rhsSlot else a.itemSlot

def ValueComponent.graph (a : ValueComponent) : NestedValueSolver.Graph 3 Unit :=
  fun n => if n = rhsNode then .record [(a.nextLabel,retNode)] else .var

/-- The lower bound is one-way. In particular there is no edge from
the return binder to the rhs merely because the rhs mentions it. -/
def originalEdges : List (NestedValueSolver.Edge 3) :=
  [(rhsNode,retNode),(retNode,itemNode),(itemNode,retNode)]

def rowLe (_ _ : Unit) : Prop := True
def rowCheck (_ _ : Unit) : Bool := true

abbrev Scheme := RegularSchemeInference.Scheme 3 Unit

def bottomInstantiation (s : Scheme) : Graph Unit (Fin 3 ⊕ Unit) :=
  s.instantiate (fun _ : Unit => .bottom) (fun _ => .bottom)

def explicitLoop (label : Nat) : Graph Unit Unit :=
  fun _ => .record label () .emptyRecord

/-- Compare at every finite observation depth without a solver or a
common ambient identity between the two graphs. -/
def Across {A B : Type} (g : Graph Unit A) (u : A)
    (h : Graph Unit B) (v : B) : Prop :=
  ∀ depth, StructuralBase.Subtype rowLe
    ((g u).eval (observe g depth)) ((h v).eval (observe h depth))

/-- Independently checkable input: the original S2 prefix has the real
recursive operand, its actual typed binder entry, and exact ordinal-one
record equation. Nothing here demands a solution, closed model, role
selection, a reverse rhs bound or positive K2. -/
structure WrittenPayload (f : File) (q : Nat) (c : Call)
    (t : Tape) (p : TypedPrefix) (r : RecTyping) : Prop where
  tape : ExactTape f q c t
  executablePrefix : Lower576.lower t = some p
  prefixExact : ExactPrefix f q c t p
  recursiveEntry : r ∈ p.recs
  sourceOperand : ∃ n arg, c.item.value = .recCall n arg ∧
    p.call.item = .earlierReturn r.owner n r.param arg
  rhsEquation : p.equations[1]? = some
    ⟨r.rhsSlot,.record r.fieldKey (.variable r.returnedSlot) (.primitive .emptyRecord [])⟩
  endpoints : p.intervals = [(r.rhsSlot,r.returnedSlot),(r.returnedSlot,p.call.itemSlot),
    (p.call.itemSlot,r.returnedSlot)]

structure RegularSolution (a : ValueComponent) (s : Scheme) : Prop where
  actualInference : RegularSchemeInference.infer rowCheck a.graph originalEdges itemNode = some s
  sound : RegularNestedModels.Models rowLe a.graph originalEdges (bottomInstantiation s) Sum.inl
  principalItem : ∀ (A : Type) (g : Graph Unit A) (val : Fin 3 → A),
    RegularNestedModels.Models rowLe a.graph originalEdges g val →
    Across (bottomInstantiation s) (.inl itemNode) g (val itemNode)
  observedCycle :
    Across (bottomInstantiation s) (.inl itemNode) (explicitLoop a.nextLabel) () ∧
    Across (explicitLoop a.nextLabel) () (bottomInstantiation s) (.inl itemNode)

/-- Fixed I-114 source-to-solver goal for the original unary record
payload; no total reconstruction of the surrounding nominal list or
K2 selector is claimed. -/
def SurfaceRecursivePrincipalGoal582 : Prop :=
  ∃ lower : Tape → Option ValueComponent,
    ∀ (f : File) (q : Nat) (c : Call) (t : Tape) (p : TypedPrefix) (r : RecTyping),
      SyntaxScope f → CallAt f q c → Emit574.emit f q = some t →
      WrittenPayload f q c t p r →
      ∃ a s, lower t = some a ∧
        a.retSlot = r.returnedSlot ∧ a.rhsSlot = r.rhsSlot ∧
        a.itemSlot = p.call.itemSlot ∧ a.nextLabel = r.fieldKey ∧
        originalEdges.map (fun (l,u) => (a.physical l,a.physical u)) = p.intervals ∧ Function.Injective a.physical ∧
        RegularSolution a s

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
