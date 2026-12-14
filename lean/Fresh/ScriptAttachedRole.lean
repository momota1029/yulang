import Fresh.ScriptIndexRole
import Fresh.IntervalImplAttached

/-! §6.2–4. Reopen a two-input role in the caller's dictionary
    environment. The method name and associated output are parameters.
    Only the input head participates in the choice of implementation. -/
namespace Fresh.Effect.ScriptRows.Index.Report
open Fresh.Interval
open Impl.Program
open Named (Term Value)
open Where (Dictionary)

variable {n : Nat} {g : Report} {p : Impl.Program} {v : Center.Declarations}
  {r k : Nat} {owner key : Value} {m : Impl.Method} {d : Dictionary}
  {xs arg out : Value → Prop} {left right target : Row n}

/-- The owner and key computed in this call must fit the selected
    inputs. The postcondition cannot resolve an ambiguous head. -/
def Call (g : Report) (p : Impl.Program) (v : Center.Declarations) (r k : Nat)
    (owner key : Value) (d : Dictionary) (xs arg out : Value → Prop)
    (left right target : Row n) :=
  p.resolve v (attached r owner key) = some d ∧
  (∃ t, d.answer k = some t ∧ g.accepts xs arg (· = owner) (· = key) (· = t) out) ∧
  ∀ o, g.forced left right g.finalRow o → target o

theorem call_exact (ok : g.check = true) (mem : m ∈ (p.roles r).methods)
    (sig : m.ty = signature k) :
    g.Call p v r k owner key d xs arg out left right target ↔
      p.Valid v ∧ p.registry.Derives (attached r owner key) d ∧
      p.registry.pick (attached r owner key) = some d.impl ∧
      Sub xs (· = owner) ∧ Sub arg (· = key) ∧
      (∃ t, d.answer k = some t ∧ out t ∧
        p.HasBody v m (attached r owner key) d (.arr owner (.arr key t))) ∧
      ∀ o, join left right o → target o := by
  rw [Call,attached_exact mem sig,(g.flow ok left right).2]
  constructor
  · rintro ⟨⟨valid,derives,sel,t,eq,body⟩,⟨u,ans,h⟩,rows⟩
    obtain rfl := Option.some.inj (eq.symm.trans ans)
    obtain ⟨a,b,c⟩ := (g.discharge ok ..).mp h
    exact ⟨valid,derives,sel,a,b,⟨_,eq,c _ rfl,body⟩,rows⟩
  · rintro ⟨valid,derives,sel,a,b,⟨t,eq,c,body⟩,rows⟩
    exact ⟨⟨valid,derives,sel,t,eq,body⟩,
      ⟨t,eq,(g.discharge ok ..).mpr ⟨a,b,fun z h => h.symm ▸ c⟩⟩,rows⟩

theorem read_field {A : Type} {fields : Nat → Option Term} {slots : Nat → Option A}
    {typed : A → Value → Prop} {j : Nat}
    (ok : g.check = true) (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k)
    (call : g.Call p v r k owner key d xs arg out left right target)
    (checked : Projection.check (p.registry.rule d.impl) k (fields j) = true)
    (ready : ∀ σ, (p.registry.rule d.impl).head.apply σ = attached r owner key →
      Projection.Fits typed fields slots σ) :
    (∃ x t, slots j = some x ∧ typed x t ∧ out t) ∧
    (∀ o, join left right o → target o) := by
  obtain ⟨_,_,_,_,_,⟨t,eq,h,_⟩,rows⟩ := (call_exact ok mem sig).mp call
  obtain ⟨x,u,slot,ans,value,_⟩ := Projection.read mem sig call.1 checked ready
  obtain rfl := Option.some.inj (eq.symm.trans ans)
  exact ⟨⟨x,_,slot,value,h⟩,rows⟩

end Fresh.Effect.ScriptRows.Index.Report
