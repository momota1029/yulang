import Fresh.IntervalImplDispatch

/-! §6.2–4. A companion impl supplies the enclosing receiver before
    the explicit input. The associated result follows selection.
    A direct field projection can be checked at the declaration and
    specialized without reading a dictionary at runtime. -/
namespace Fresh.Interval.Impl.Program
open Named (Term Value eval)
open Where (Goal Dictionary)

def attached (role : Nat) (owner key : Value) : Goal := ⟨role,[owner,key]⟩

def signature (k : Nat) : Named.Tree Port :=
  .arr (.var (.input 0)) (.arr (.var (.input 1)) (.var (.assoc k)))

variable {p : Program} {v : Center.Declarations} {r k : Nat}
  {owner key : Value} {m : Method} {d : Dictionary}

/-- The same resolution which certifies the body must select a unique
    input head, before the caller constrains the associated output. -/
theorem attached_exact (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k) :
    p.resolve v (attached r owner key) = some d ↔
      p.Valid v ∧ p.registry.Derives (attached r owner key) d ∧
      p.registry.pick (attached r owner key) = some d.impl ∧
      ∃ out, d.answer k = some out ∧
        p.HasBody v m (attached r owner key) d (.arr owner (.arr key out)) := by
  rw [resolve_exact]
  refine ⟨fun ⟨ok,run⟩ => ⟨ok,run,?_,?_⟩,fun ⟨ok,run,_⟩ => ⟨ok,run⟩⟩
  · cases run with
    | intro sel _ _ _ _ => exact (p.registry.pick_exact _ _).mpr sel
  · have cert := certify ok run
    have out := cert.ports mem (.assoc k) (by simp [sig,signature,Universal.names])
    have body := hasBody cert mem
    rw [sig,signature] at body
    exact ⟨_,out,body⟩

namespace Projection

/-- A field type and an associated output must coincide before
    substituting concrete arguments, even if those arguments coincide. -/
def check (rule : Where.Rule) (k : Nat) (field : Option Term) : Bool :=
  match field with
  | none => false
  | some t => decide (rule.outputs.lookup k = some (lift t))

theorem check_exact (rule k field) :
    check rule k field = true ↔
      ∃ t, field = some t ∧ rule.outputs.lookup k = some (lift t) := by
  cases field <;> simp [check]

variable {A : Type}

/-- Values in the receiver have the types of the substituted fields.
    The layout uses the head's parameter numbering. -/
def Fits (typed : A → Value → Prop) (fields : Nat → Option Term)
    (slots : Nat → Option A) (σ : Named.Env) :=
  ∀ j t, fields j = some t → ∃ x, slots j = some x ∧ typed x (eval σ t)

/-- Once compiled, the method result is just the selected slot.
    The input key is evaluated by the caller even if the body ignores it. -/
theorem read (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k)
    (run : p.resolve v (attached r owner key) = some d)
    {fields : Nat → Option Term} {slots : Nat → Option A} {typed : A → Value → Prop}
    {j : Nat} (checked : check (p.registry.rule d.impl) k (fields j) = true)
    (ready : ∀ σ, (p.registry.rule d.impl).head.apply σ = attached r owner key →
      Fits typed fields slots σ) :
    ∃ x out, slots j = some x ∧ d.answer k = some out ∧ typed x out ∧
      p.HasBody v m (attached r owner key) d (.arr owner (.arr key out)) := by
  obtain ⟨_,derives,_,out,answer,body⟩ := (attached_exact mem sig).mp run
  obtain ⟨t,field,eq⟩ := (check_exact ..).mp checked
  cases derives with
  | @intro _ i σ ds ys _ hit _ _ prod =>
    obtain ⟨x,slot,ok⟩ := ready σ hit j t field
    have answer' : (Dictionary.node i ys ds).answer k = some (eval σ t) := by
      change (p.registry.rule i).outputs.lookup k = some (lift t) at eq
      rw [Dictionary.answer,produce_exact prod,lookup_map,eq,Option.map_some,lift_exact]
    have same := Option.some.inj (answer.symm.trans answer')
    exact ⟨x,out,slot,answer,same.symm ▸ ok,body⟩

end Projection
end Fresh.Interval.Impl.Program
