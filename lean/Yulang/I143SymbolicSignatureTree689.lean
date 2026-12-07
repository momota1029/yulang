import Yulang.I143PlanPrincipality689

/-! A solver-display-independent, uninstantiated signature tree.
Nonresuming arms retain a symbolic residual until aliasing is known;
resuming arms retain the issued occurrence. The same source references
drive value slots and invariant effect atoms. -/
namespace Yulang.I143.C689.SymbolicSignatureTree
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Row rowEmpty)
open C680.FreeAxisFamily (row)
open SymbolicCenter (Ref)
open SymbolicFamilyRows (Occ Ground Rel GroundHandled instantiate codesFaithfully)
open FamilyObligations (Plan)

inductive RowPlan (n : Nat) where
  | empty
  | emits : Ref n → RowPlan n
  | remaining : Ref n → Ref n → RowPlan n

def RowPlan.numeric (k : Ref n → Nat) : RowPlan n → Row
  | .empty => rowEmpty
  | .emits r => row (k r)
  | .remaining r h => CommonSignedRows.commonResidual [k h] (row (k r))

def RowPlan.holds (v : Fin n → Ty) : RowPlan n → Ground → Prop
  | .empty,_ => False
  | .emits r,q => Rel (instantiate v ⟨r,[0]⟩) q
  | .remaining r h,q => Rel (instantiate v ⟨r,[0]⟩) q ∧
      ¬ GroundHandled (instantiate v ⟨h,[]⟩) q

theorem row_exact (a b : Nat) (w : List Int) :
    row a (b,w) ↔ a = b ∧ [0] = w := by
  change (∃ source, source ∈ [Directed.raw a] ∧
    CommonSignedRows.encodeOccurrence source = (b,w)) ↔ _
  constructor
  · rintro ⟨src,mem,eq⟩
    obtain rfl := List.mem_singleton.mp mem
    change (a,([0] : List Int)) = (b,w) at eq
    exact Prod.mk.inj eq
  · rintro ⟨rfl,rfl⟩
    exact ⟨Directed.raw a,List.mem_cons_self,rfl⟩

theorem emits_match (v : Fin n → Ty) (k : Ref n → Nat)
    (faithful : codesFaithfully v k) (r : Ref n) (q : Occ n) :
    (.emits r : RowPlan n).holds v (instantiate v q) ↔ row (k r) (k q.target,q.weight) := by
  rw [row_exact]
  change (_ ∧ _ ∧ _) ↔ _
  exact ⟨fun ⟨d,e,w⟩ => ⟨(faithful r q.target).mpr ⟨d,e⟩,w⟩,
    fun ⟨s,w⟩ => ⟨((faithful r q.target).mp s).1,((faithful r q.target).mp s).2,w⟩⟩

theorem signed_projection_exact (v : Fin n → Ty) (k : Ref n → Nat)
    (faithful : codesFaithfully v k) (p : RowPlan n) (q : Occ n) :
    p.holds v (instantiate v q) ↔ p.numeric k (k q.target,q.weight) := by
  cases p with
  | empty => rfl
  | emits r => exact emits_match v k faithful r q
  | remaining r h =>
    change (RowPlan.emits r).holds v (instantiate v q) ∧
      ¬ GroundHandled (instantiate v ⟨h,[]⟩) (instantiate v q) ↔
        row (k r) (k q.target,q.weight) ∧
        ¬ CommonSignedRows.Capturable [k h] (k q.target,q.weight)
    rw [emits_match v k faithful r q,SymbolicFamilyRows.handled_inst,
      SymbolicFamilyRows.numeric_only_after_instantiation v k faithful h q]

inductive Arg (n : Nat) where
  | one : Fin n → Arg n
  | any
inductive Ret (n : Nat) where
  | one : Fin n → Ret n
  | withUnit : Fin n → Ret n

def Arg.read (v : Fin n → Ty) : Arg n → CommonEffectRequestGeneration.Computation
  | .one i => C679.LetEta.pure (v i)
  | .any => LiteralResume.anyInput

def Ret.read (v : Fin n → Ty) : Ret n → Ty
  | .one i => v i
  | .withUnit i => .union (v i) (.base .unit)

inductive Value (n : Nat) where
  | arrow : Arg n → Ret n → RowPlan n → Value n
  | pair : Value n → Value n → Value n

def compile : Plan n → Value n
  | .leaf l => match l.arm with
    | .send => .arrow (.one l.refs.handler.center) (.one l.refs.request.center) (.emits l.refs.request)
    | .literal _ => .arrow .any (.one l.refs.request.center) (.emits l.refs.request)
    | .discard => .arrow .any (.withUnit l.refs.request.center) (.remaining l.refs.request l.refs.handler)
  | .pair a b => .pair (compile a) (compile b)

def evaluate (v : Fin n → Ty) (k : Ref n → Nat) : Value n → Ty
  | .arrow a b r => Common.arrow (a.read v).1 (a.read v).2 (b.read v) (r.numeric k)
  | .pair a b => Common.pair (evaluate v k a) (evaluate v k b)

theorem numeric_agrees (p : Plan n) (v : Fin n → Ty) (k : Ref n → Nat) :
    evaluate v k (compile p) = FamilyObligations.value v k p := by
  induction p with
  | leaf l => cases h : l.arm <;> simp only [compile,h,evaluate,FamilyObligations.value,
      FamilyObligations.Leaf.minimum,Arg.read,Ret.read,RowPlan.numeric] <;> rfl
  | pair a b ha hb => simp only [compile,evaluate,FamilyObligations.value,ha,hb]

theorem returned_signature_exact (table : List (Ref n)) (t : Yulang.I141.C675.Resolved 1) (p : Plan n)
    (ret : FamilyPlanEntry.infer table t = .symbolic p) (v : Fin n → Ty) (k : Ref n → Nat)
    (out : CommonEffectRequestGeneration.Computation) :
    CommonEffectRecursiveSource.Typing (FamilyBundle.semantics table v k) [] t.embed out ↔
    Core.PresenceGeneration.Comp.le Common.model (C679.LetEta.pure (evaluate v k (compile p))) out := by
  rw [numeric_agrees]
  exact PlanPrincipality.symbolic_principal table t p ret v k out

end Yulang.I143.C689.SymbolicSignatureTree
