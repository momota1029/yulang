import Fresh.EffectJointHandler
import Fresh.EffectDefaultPrincipal
import Fresh.EffectPolyTotal

/-! The source judgment checks real request payloads and reply
    binders. Each invocation charges only those defaults whose
    field may be absent in this invocation's input shape. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults Yulang
variable {k : Nat} {S : Type}

def Declares (f : Function) (Γ : Context k) (a : Slots k f.erase.count)
    (m : Graph 0 S) (v : Ref k → S) :=
  ∃ sig, Checks (order m v) f.positional f.body Γ f.params a sig ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    ∀ p ∈ sig.params, p.Decl (order m v)

theorem declares_iff (f : Function) (Γ : Context k) (a) (m : Graph 0 S) (v) :
    Declares f Γ a m v ↔ f.erase.Valid Γ a m v := by
  constructor
  · rintro ⟨sig,h,r,p⟩
    exact ⟨sig,(checks_exact ..).mp h,r,p⟩
  · rintro ⟨sig,h,r,p⟩
    exact ⟨sig,(checks_exact ..).mpr h,r,p⟩

def Invokes (f : Function) (Γ caller : Context k) (a : Slots k f.erase.count)
    (tag : Ref k) (args : Arguments) (m : Graph 0 S) (v : Ref k → S)
    (entry : Poly.Entry k) (row : List Nat) :=
  ∃ sig act input z,
    Checks (order m v) f.positional f.body Γ f.params a sig ∧
    args.Types (order m v) caller empty tag act ∧
    Supplies sig.params act.view act.call input ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    Pattern.Typing sig.params (order m v) input.src ∧
    Applied sig.fn.nodes (order m v) sig.fn.root input.rest z ∧
    entry = ⟨sig.fn.nodes,⟨z,f.positional.length - args.arity⟩⟩ ∧
    ∀ op, Needed input.src f.params op → op.parent ∈ row

theorem invokes_iff (f : Function) (Γ caller : Context k) (a tag args) (m : Graph 0 S)
    (v entry row) :
    Invokes f Γ caller a tag args m v entry row ↔
      f.erase.Instance Γ caller a tag args m v entry ∧
      ∀ op, Needed (shape args) f.params op → op.parent ∈ row := by
  constructor
  · rintro ⟨sig,act,i,z,h,ty,s,r,p,app,b,allowed⟩
    refine ⟨⟨sig,act,i,z,(checks_exact ..).mp h,ty,s,r,p,app,b⟩,?_⟩
    intro op need
    have eq := same_effects (shape_same ty s) f.params op
    simp only [effects_exact] at eq
    exact allowed op (eq.mpr need)
  · rintro ⟨⟨sig,act,i,z,h,ty,s,r,p,app,b⟩,allowed⟩
    refine ⟨sig,act,i,z,(checks_exact ..).mpr h,ty,s,r,p,app,b,?_⟩
    intro op need
    have eq := same_effects (shape_same ty s) f.params op
    simp only [effects_exact] at eq
    exact allowed op (eq.mp need)

def Types (f : Function) (Γ : Context k) (tag : Ref k) (m : Graph 0 S) (v : Ref k → S)
    (row : List Nat) (s : Poly.Locals k) :
    (b : Poly.Uses) → Slots k (b.count f.erase) → Slot k → Prop
  | .result i, _, z => ∃ entry, s i = some entry ∧ entry.slot = z
  | .letVal x rhs b, a, z =>
    ∃ t, rhs.Types (order m v) (Poly.ctx s) t ∧
      Types f Γ tag m v row (save s x (Poly.plain t)) b a z
  | .call x args b, a, z =>
    ∃ entry, Invokes f Γ (Poly.ctx s) (first a) tag args m v entry row ∧
      Types f Γ tag m v row (save s x entry) b (last a) z
  | .apply x fn arg b, a, z =>
    ∃ g, s fn = some g ∧ ∃ t, arg.Types (order m v) (Poly.ctx s) t ∧ ∃ next,
      (0 < g.slot.left ∧ Applied g.nodes (order m v) g.slot.ty [t] next.ty ∧
        next.left = g.slot.left - 1) ∧
      Types f Γ tag m v row (save s x ⟨g.nodes,next⟩) b a z

theorem types_iff (f : Function) (Γ : Context k) (tag) (m : Graph 0 S) (v row s b a z) :
    Types f Γ tag m v row s b a z ↔
      b.Types f.erase Γ tag m v s a z ∧ (∀ op, Needs f op b → op.parent ∈ row) := by
  induction b generalizing s with
  | result => simp [Types,Poly.Uses.Types,Needs]
  | letVal x rhs b ih =>
    constructor
    · rintro ⟨t,h,tail⟩
      obtain ⟨body,eff⟩ := (ih ..).mp tail
      exact ⟨⟨t,h,body⟩,eff⟩
    · rintro ⟨⟨t,h,tail⟩,eff⟩
      exact ⟨t,h,(ih ..).mpr ⟨tail,eff⟩⟩
  | apply x fn arg b ih =>
    constructor
    · rintro ⟨g,h,t,ty,next,applied,tail⟩
      obtain ⟨body,eff⟩ := (ih ..).mp tail
      exact ⟨⟨g,h,t,ty,next,applied,body⟩,eff⟩
    · rintro ⟨⟨g,h,t,ty,next,applied,tail⟩,eff⟩
      exact ⟨g,h,t,ty,next,applied,(ih ..).mpr ⟨tail,eff⟩⟩
  | call x args b ih =>
    simp only [Types,Poly.Uses.Types,ih,invokes_iff,Needs]
    constructor
    · rintro ⟨entry,⟨inv,left⟩,rest,right⟩
      exact ⟨⟨entry,inv,rest⟩,fun op hit => hit.elim (left op) (right op)⟩
    · rintro ⟨⟨entry,inv,rest⟩,all⟩
      exact ⟨entry,⟨inv,fun op h => all op (.inl h)⟩,rest,fun op h => all op (.inr h)⟩

namespace Block
variable (e : Block)
abbrev size := e.erase.size

def Typing (z : Ref e.size) (n : Nat) (m : Graph 0 S) (v : Ref e.size → S) (row : List Nat) :=
  Declares e.fn (Poly.frozen e.captured) (first (fresh e.erase.count)) m v ∧
    Types e.fn (Poly.frozen e.captured) (token e.erase.count) m v row (Poly.initial e.captured)
      e.body (last (fresh e.erase.count)) ⟨z,n⟩

theorem typing_iff (z n) (m : Graph 0 S) (v row) :
    e.Typing z n m v row ↔ e.erase.Typing z n m v ∧ e.effects ⊆ row := by
  rw [Typing,declares_iff,types_iff,← and_assoc,e.least]
  rfl

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
