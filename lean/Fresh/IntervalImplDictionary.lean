import Fresh.IntervalImplSpecialize

/-! Certification is about every node of the actual dictionary tree,
    with concrete inputs and associated results at that node. -/
namespace Fresh.Interval.Impl.Program
open Where (Dictionary Goal)

variable (p : Program) (v : Center.Declarations)

def Valid :=
  p.registry.Valid ∧ ∀ i ∈ p.registry.visible,
    Generic v p.roles (p.registry.rule i) (p.bodies i)

def accepts :=
  p.registry.check && p.registry.visible.all fun i =>
    check v p.roles (p.registry.rule i) (p.bodies i)

theorem accepts_exact : p.accepts v = true ↔ p.Valid v := by
  simp only [accepts,Valid,Bool.and_eq_true,Where.Registry.check_exact,
    List.all_eq_true,check_exact]

def resolve (g : Goal) := if p.accepts v then p.registry.resolve g else none

inductive Certified (p : Program) (v : Center.Declarations) : Goal → Dictionary → Prop where
  | node {g : Goal} {i σ ds ys} :
    p.registry.Selected g i →
    (p.registry.rule i).head.apply σ = g →
    (p.roles g.role).Valid →
    g.args.length = (p.roles g.role).arity →
    (∀ k ∈ (p.roles g.role).keys, ∃ u, Where.lookup k ys = some u) →
    Implements v (context p.roles g (.node i ys ds) ((p.registry.rule i).children σ) ds)
      (p.roles g.role) (p.bodies i) (actual g (.node i ys ds)) →
    ((p.registry.rule i).children σ).length = ds.length →
    (∀ pair ∈ ((p.registry.rule i).children σ).zip ds, Certified p v pair.1 pair.2) →
    Certified p v g (.node i ys ds)

variable {p v} {g : Goal} {d : Dictionary}

theorem certify (ok : p.Valid v) (h : p.registry.Derives g d) : p.Certified v g d := by
  induction h with
  | @intro g i σ ds ys sel hit len _ out ih =>
    have generic := ok.2 i sel.1.1
    subst g
    refine .node sel rfl generic.1.head.1 ?_ (outputs_total generic.1 out) (specialize generic out len _) len ih
    simp only [Where.Pattern.apply,List.length_map]
    exact generic.1.head.2

def portValue (g : Goal) (d : Dictionary) : Port → Option Named.Value
  | .input i => g.args[i]?
  | .assoc k => d.answer k

/-- No method in a certified dictionary reads a missing parameter. -/
theorem Certified.ports {m : Method} (h : p.Certified v g d)
    (mem : m ∈ (p.roles g.role).methods) (x) (ref : x ∈ Universal.names m.ty) :
    portValue g d x = some (actual g d x) := by
  cases h with
  | node _ _ valid arity total _ _ _ =>
    have ok := valid.2.2 _ mem x ref
    cases x with
    | input j =>
      have lt : j < g.args.length := arity.symm ▸ (show j < (p.roles g.role).arity from ok)
      simp only [portValue,actual,Impl.ports,List.getElem?_eq_getElem lt,Option.getD_some]
    | assoc k =>
      obtain ⟨u,hit⟩ := total k ok
      simp only [portValue,actual,Impl.ports,Dictionary.answer,hit,Option.getD_some]

theorem resolve_exact (p : Program) (v g d) :
    p.resolve v g = some d ↔ p.Valid v ∧ p.registry.Derives g d := by
  unfold resolve
  split
  · rename_i h
    have ok := (p.accepts_exact v).mp h
    rw [Where.Registry.resolve_exact,and_iff_right ok.1,and_iff_right ok]
  · rename_i no
    simp [mt (p.accepts_exact v).mpr no]

theorem resolve_sound (h : p.resolve v g = some d) : p.Certified v g d :=
  let ok := (p.resolve_exact _ _ _).mp h
  certify ok.1 ok.2

theorem certified_exact (p : Program) (v g d) :
    p.resolve v g = some d ↔
      p.Valid v ∧ p.registry.Derives g d ∧ p.Certified v g d := by
  rw [resolve_exact]
  exact ⟨fun ⟨ok,h⟩ => ⟨ok,h,certify ok h⟩,fun ⟨ok,h,_⟩ => ⟨ok,h⟩⟩

theorem rejection (p : Program) (v g) :
    p.resolve v g = none ↔ ¬ (p.Valid v ∧ ∃ d, p.registry.Derives g d) := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  simp only [resolve_exact,exists_and_left]

theorem terminates (h : p.accepts v = true) (g) : ¬ p.registry.Infinite g :=
  Where.Registry.terminates ((p.accepts_exact v).mp h).1 g

end Fresh.Interval.Impl.Program
