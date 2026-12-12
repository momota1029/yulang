import Fresh.IntervalImplDictionary

/-! Connecting concrete role uses to typed dictionaries. Here the method
    takes a receiver and returns a result built from self, associated
    outputs and constructors. Extra local type parameters are excluded. -/
namespace Fresh.Interval.Impl
open Named (Tree Value eval)
open Scc.Constrained (Result Guard)
open Universal (subst)

def result : Result → Tree Port
  | .self => .var (.input 0)
  | .assoc k => .var (.assoc k)
  | .param _ => .any
  | .atom b => .atom b
  | .any => .any
  | .app k a => .app k (result a)
  | .arr a b => .arr (result a) (result b)

theorem result_exact {t : Result} (closed : t.params = []) {d : Where.Dictionary}
    {out : Named.Env} (answers : ∀ k ∈ t.outputs, d.answer k = some (out k))
    (i u params) :
    subst (actual ⟨i,[u]⟩ d) (result t) = t.interpret u params out := by
  induction t with
  | param => contradiction
  | assoc k =>
    simp only [result,subst,actual,ports,answers k List.mem_cons_self,Option.getD_some,Result.interpret]
  | app _ a ih => rw [result,subst,ih closed answers,Result.interpret]
  | arr a b ha hb =>
    obtain ⟨l,r⟩ := List.append_eq_nil_iff.mp closed
    rw [Result.outputs,List.forall_mem_append] at answers
    rw [result,subst,ha l answers.1,hb r answers.2,Result.interpret]
  | _ => rfl

namespace Program
variable {p : Program} {v : Center.Declarations} {w : Where.World}

theorem provides (ok : p.accepts v = true) (same : w.registry = p.registry)
    (i u keys out) :
    w.Provides i u keys out ↔ ∃ d, p.resolve v ⟨i,[u]⟩ = some d ∧
      p.Certified v ⟨i,[u]⟩ d ∧ ∀ k ∈ keys, d.answer k = some (out k) := by
  have valid := (p.accepts_exact v).mp ok
  simp only [Where.World.Provides,same,valid.1,true_and]
  apply exists_congr
  intro d
  rw [resolve_exact,and_iff_right valid]
  exact ⟨fun ⟨h,a⟩ => ⟨h,certify valid h,a⟩,fun ⟨h,_,a⟩ => ⟨h,a⟩⟩

def HasBody (p : Program) (v : Center.Declarations) (m : Method) (g : Where.Goal)
    (d : Where.Dictionary) (ty : Value) :=
  ∃ σ ds ys e, d = .node d.impl ys ds ∧
    (p.registry.rule d.impl).head.apply σ = g ∧
    body (p.bodies d.impl) m = some e ∧
    LetPoly.Typing v (context p.roles g d ((p.registry.rule d.impl).children σ) ds) e ty

theorem hasBody {g d} (cert : p.Certified v g d) {m} (mem : m ∈ (p.roles g.role).methods) :
    p.HasBody v m g d (subst (actual g d) m.ty) := by
  cases cert with
  | node _ hit _ _ _ methods _ _ =>
    obtain ⟨e,found,ty⟩ := methods m mem
    exact ⟨_,_,_,e,rfl,hit,found,ty⟩

theorem dispatch (ok : p.accepts v = true) (same : w.registry = p.registry)
    {r : Guard} {i t} (site : r.action = .role i t) (closed : t.params = [])
    {m : Method} (mem : m ∈ (p.roles i).methods)
    (sig : m.ty = .arr (.var (.input 0)) (result t))
    {σ f} (used : w.Checks v σ f r) :
    let u := eval σ r.dot.receiver
    ∃ d y, p.resolve v ⟨i,[u]⟩ = some d ∧ p.Certified v ⟨i,[u]⟩ d ∧
      p.HasBody v m ⟨i,[u]⟩ d (.arr u y) ∧ Center.Le v y (σ r.dot.site.caller) := by
  simp only [Where.World.Checks,site] at used
  obtain ⟨le,_,provided⟩ := used
  obtain ⟨d,run,cert,answers⟩ := (provides ok same _ _ _ _).mp provided
  have h := hasBody cert mem
  rw [sig,subst,result_exact closed answers _ _ (f r).params] at h
  exact ⟨d,_,run,cert,h,le⟩

end Program
end Fresh.Interval.Impl
