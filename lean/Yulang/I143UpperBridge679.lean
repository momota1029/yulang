import Yulang.I143StructuredUpper679
import Yulang.I143ScopedUpper679
import Yulang.PresenceOpenTailGenerationLowering

/-! A checked syntactic route to the structured-upper theorem. The
proposed captures are accepted only after reconstructing both *whole*
endpoints and comparing with the original syntax. In particular a
live bound variable cannot silently become a captured type or row. -/
namespace Yulang.I143.C679.UpperBridge
open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open StructuredUpper (Capture)

variable {scopes : Nat} {α : Type}

def drop : α ⊕ Fin 1 → CompTerm α
  | .inl a => .var a
  | .inr _ => .pure .bottom

def extract [DecidableEq α] (source target : TyTerm (α ⊕ Fin 1)) : Option (Capture α) :=
  match source,target with
  | .arrow _ ri r ro, .arrow (.arrow d ei q eo) ti t to =>
    let proposal : Capture α :=
      ⟨ri.subst drop,ro.subst drop,ti.subst drop,to.subst drop,ei.subst drop,eo.subst drop,
        r.subst drop,t.subst drop,d.subst drop,q.subst drop⟩
    if (source,target) = proposal.sides then some proposal else none
  | _,_ => none

theorem extract_exact [DecidableEq α] (source target : TyTerm (α ⊕ Fin 1)) (c : Capture α)
    (yes : extract source target = some c) : (source,target) = c.sides := by
  unfold extract at yes
  split at yes
  next s ri r ro d ei q eo ti t to =>
    dsimp only at yes
    split at yes
    next verified =>
      cases yes
      exact verified
    next => contradiction
  next => contradiction

def tryOne [DecidableEq α] : Formula scopes α → Option (Formula scopes α)
  | .forallTypes 1 (.core (.tyLe a b)) => (extract a b).map (fun c => c.lower)
  | _ => none

theorem tryOne_exact [DecidableEq α] (f g : Formula scopes α)
    (yes : tryOne f = some g) (e : α → Computation) : g.Holds e ↔ f.Holds e := by
  unfold tryOne at yes
  split at yes
  next a b =>
    obtain ⟨c,found,rfl⟩ := Option.map_eq_some_iff.mp yes
    have verified := extract_exact a b c found
    have sa := congrArg Prod.fst verified
    have sb := congrArg Prod.snd verified
    change a = c.sides.1 at sa
    change b = c.sides.2 at sb
    rw [sa,sb]
    exact c.lower_exact e
  next => contradiction

def reduce [DecidableEq α] (f : Formula scopes α) : Formula scopes α :=
  (tryOne f).getD f

theorem reduce_exact [DecidableEq α] (f : Formula scopes α) (e : α → Computation) :
    (reduce f).Holds e ↔ f.Holds e := by
  unfold reduce
  cases yes : tryOne f with
  | none => rfl
  | some g => exact tryOne_exact f g yes e

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core a
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes n a => reduce (.forallTypes n (pass a))

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes β d f).Holds e ↔ f.Holds e
  | _, _, .core _, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and a b, e => and_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .or a b, e => or_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .existsSlot a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .existsTypes _ a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .forallTypes n a, e => by
    letI := d
    exact (reduce_exact (Formula.forallTypes n (pass a)) e).trans
      (forall_congr' fun _ => pass_exact inferInstance a _)

/-- Dual upper substitution may expose a *literal structured upper*.
This pass leaves all cases it does not recognize as exact residuals. -/
def linked [DecidableEq α] (f : Formula scopes α) : Formula scopes α :=
  pass (ScopedUpper.pass f)

theorem linked_exact [DecidableEq α] (f : Formula scopes α) (e : α → Computation) :
    (linked f).Holds e ↔ f.Holds e :=
  (pass_exact inferInstance _ e).trans (ScopedUpper.pass_exact f e)

end Yulang.I143.C679.UpperBridge
