import Fresh.UnionActionProof
import Fresh.UnionFrameBound

/-! Full interface for caller-handled tail producers. Inference chooses
    methods, then the shared SCC compiler emits a reloadable image.
    A failed selection yields no entries, even for an unused definition. -/
namespace Fresh.Interval.UnionFlow.Tail.Package
open Specialize (Report load key)
variable {n : Nat} (p : Package n)

def compile : Report :=
  match p.resolve with
  | none => ⟨none,0⟩
  | some c => Specialize.produce (p.lower c)

def Valid := p.Closed ∧ ∃ c, p.Selected c ∧ ∃ rel, p.Solution c rel

structure Guarantees (out : Report) : Prop where
  success : (∃ file, out.packed = some file) ↔ p.Valid
  methods : ∀ file, out.packed = some file → ∃ c, p.Selected c ∧ p.Methods c
  locals : ∀ file, out.packed = some file → ∀ c, p.Selected c →
    ∀ i ∈ p.names, ((p.lower c).defs i).body.Effects
  prerequisites : ∀ a, (walk (reverse p.roles.needs) []
    (p.roles.catalog.failures p.roles.needs a)).pops ≤ 2 * p.roles.needs.length
  selected : ∀ c, p.Selected c → Specialize.Guarantees (p.lower c) out
  complete : ∀ i a, (∃ file e, out.image = some file ∧ (load file).read (key i a) = some e) ↔
    ∃ r, p.Supports i a r
  principal : ∀ file, out.image = some file → ∀ i a e, (load file).read (key i a) = some e →
    ∀ r, p.Supports i a r ↔ ∀ k ∈ e.returns, r k
  execute : ∀ file, out.image = some file → ∀ i a e, (load file).read (key i a) = some e →
    ∃ c, p.Selected c ∧ ∀ depth (v : Value), v.kind = a →
      Specialize.drive (load file) depth (key i a) v = p.reference c depth i v ∧
      (Specialize.drive (load file) depth (key i a) v).Safe (fun k => k ∈ e.returns)
  expansion : ∀ r, p.stationary r = true ↔ p.FiniteContexts r
  saved : ∀ r, p.Stationary r → ∀ i ks, p.Route r i ks → ks.length + p.capacity i ≤ p.capacity r
  contexts : ∀ file, out.image = some file → ∀ r ∈ p.roots, p.stationary r = true ∧
    ∀ i ks, p.Route r i ks ↔ i ∈ (p.scan r).seen ∧ (p.decl i).part.stack = ks
  visits : (p.roots.map fun r => (p.scan r).pops).sum ≤ p.roots.length * (1 + p.graph.length)
  scopedVisits : p.Scoped → (p.roots.map fun r => (p.scan r).pops).sum ≤
    p.roots.length + p.graph.length
  stable : ∀ ns, (∀ i, i ∈ p.names ↔ i ∈ ns) →
    out.packed.isSome = ({p with names := ns} : Package n).compile.packed.isSome ∧
    ∀ i a, out.entry i a = ({p with names := ns} : Package n).compile.entry i a

theorem selected {c} (h : p.Selected c) : Specialize.Guarantees (p.lower c) p.compile := by
  rw [compile,(p.resolved c).mpr h]
  exact Specialize.end_to_end _

theorem success : (∃ file, p.compile.packed = some file) ↔ p.Valid := by
  cases eq : p.resolve with
  | none =>
    simp only [Valid,← resolved,eq,compile]
    simp
  | some c =>
    rw [(p.selected ((p.resolved c).mp eq)).success]
    simp only [Valid,← resolved,eq,Option.some.injEq,exists_eq_left',closed_eq,solution_iff]

theorem available {file} (ok : p.compile.image = some file) : p.Valid := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
  exact p.success.mp ⟨_,h⟩

theorem reorder (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns) :
    p.compile.packed.isSome = ({p with names := ns} : Package n).compile.packed.isSome ∧
    ∀ i a, p.compile.entry i a = ({p with names := ns} : Package n).compile.entry i a := by
  cases h : p.resolve with
  | none =>
    have no : ({p with names := ns} : Package n).resolve = none := by
      cases y : ({p with names := ns} : Package n).resolve with
      | none => rfl
      | some c =>
        obtain ⟨_,x⟩ := (p.resolves_congr ns same).mpr ⟨c,y⟩
        rw [h] at x
        contradiction
    rw [compile,compile,h,no]
    exact ⟨rfl,fun _ _ => rfl⟩
  | some c =>
    obtain ⟨b,y⟩ := (p.resolves_congr ns same).mp ⟨c,h⟩
    rw [compile,compile,h,y]
    simp only [p.lower_congr ns same h y]
    exact (Specialize.end_to_end _).stable ns same

theorem end_to_end : p.Guarantees p.compile where
  success := p.success
  methods := by
    intro file ok
    obtain ⟨_,c,h,_⟩ := p.success.mp ⟨file,ok⟩
    exact ⟨c,h,p.methods h⟩
  locals := by
    intro file ok c sel
    obtain ⟨_,d,h,r,sol⟩ := p.success.mp ⟨file,ok⟩
    have eq := Option.some.inj (((p.resolved c).mpr sel).symm.trans ((p.resolved d).mpr h))
    subst d
    exact Module.effects ((p.solution_iff ..).mpr sol)
  prerequisites := p.roles.catalog.reverse_work p.roles.needs
  selected := fun _ => p.selected
  complete := by
    intro i a
    cases eq : p.resolve with
    | none =>
      constructor
      · rintro ⟨_,_,bad,_⟩
        rw [compile,eq] at bad
        contradiction
      · rintro ⟨_,_,_,c,h,_⟩
        rw [← resolved,eq] at h
        contradiction
    | some c =>
      have h := (p.resolved c).mp eq
      rw [(p.selected h).verified.allInputs]
      exact exists_congr fun r => (p.supports_iff h i a r).symm
  principal := by
    intro file ok i a e hit r
    obtain ⟨_,_,sel,_⟩ := p.available ok
    rw [p.supports_iff sel]
    exact (p.selected sel).verified.result _ ok i a e hit r
  execute := by
    intro file ok i a e hit
    obtain ⟨cl,c,sel,rel,ty⟩ := p.available ok
    have verified := (p.selected sel).verified
    obtain ⟨_,_,mem,_⟩ := (verified.allInputs i a).mp ⟨file,e,ok,hit⟩
    refine ⟨c,sel,fun depth v arg => ?_⟩
    rw [p.simulation sel.1 cl ty depth i mem]
    exact verified.execution file ok i a e hit depth v arg
  expansion := p.termination
  saved := fun _ ok _ _ h => p.stack_bound ok h
  contexts := by
    intro file ok r m
    obtain ⟨_,_,⟨scope,_⟩,_⟩ := p.available ok
    have link := scope.2.2.1
    exact ⟨(p.stationary_iff r).mpr (p.linked_stationary link r),
      p.scan_contexts link (scope.2.1 r m).2.2⟩
  visits := p.total_pops
  scopedVisits := fun h => p.linear_pops h.1 (fun r m => (h.2.1 r m).2.1)
  stable := p.reorder

end Fresh.Interval.UnionFlow.Tail.Package

namespace Fresh.Interval.UnionFlow.Module
variable (m : Module)

/-- Existing scalar and locally handled programs need no caller context.
    Local actions already carry their own step budget. -/
def asPackage : Tail.Package 0 where
  names := m.names
  decl i := ⟨(m.defs i).param,.scalar (m.defs i).body⟩
  steps _ := []
  fuel := 0

theorem scalar_with_roles (w : Tail.Roles 0) : ({m.asPackage with roles := w} : Tail.Package 0).resolve = some [] := by
  have empty : ({m.asPackage with roles := w} : Tail.Package 0).roots = [] := by
    change (m.names.filterMap (fun _ => (none : Option Nat))).eraseDups = []
    induction m.names with
    | nil => rfl
    | cons _ _ ih => exact ih
  have ok : ({m.asPackage with roles := w} : Tail.Package 0).scopeCheck = true := by
    rw [Tail.Package.scopeCheck_iff]
    simp only [Tail.Package.Scoped,empty]
    simp [Tail.Package.Coherent,Tail.Package.Entry,asPackage,Tail.Part.edges,Tail.Part.links,Tail.Part.root,Tail.Package.Linked]
  rw [Tail.Package.resolve,ite_eq_left ok,empty]
  rfl

theorem scalar_resolve : m.asPackage.resolve = some [] := m.scalar_with_roles {}

theorem scalar_compile : m.asPackage.compile = Specialize.produce m := by
  rw [Tail.Package.compile,m.scalar_resolve]
  rfl

theorem scalar_supports (i a r) : m.asPackage.Supports i a r ↔ m.Supports i a r :=
  m.asPackage.supports_iff ((m.asPackage.resolved []).mp m.scalar_resolve) i a r

theorem scalar_reference (depth) : m.asPackage.reference [] depth = run m.defs depth := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    funext i v
    change eval (m.asPackage.reference [] d) (fun _ => v) (m.defs i).body = _
    rw [ih]
    rfl

end Fresh.Interval.UnionFlow.Module
