import Fresh.UnionHeadProgram

/-! Embed every resolved scalar program in the tagged compiler. Neither
    availability nor the principal result may depend on which compiler
    is used, even for a program that has no legal entry. -/
namespace Fresh.Interval.UnionFlow

namespace Module
variable (m : Module) (ds : Returns.Catalog)

def asReturns : Returns.Module where
  names := m.names
  defs := ⟨fun i => ⟨(m.defs i).param,.scalar (m.defs i).body⟩,{}⟩
  catalog := ds

/-- Keep scalar expressions intact, including their existing slot numbers.
    Every result rule has only a scalar seed, so discovery always succeeds
    even if interval constraints later reject this module. -/
def asSource : Returns.Heads.Source where
  names := m.names
  defs i := ⟨(m.defs i).param,.scalar (m.defs i).body⟩
  catalog := ds

theorem compile_source :
    (m.asSource ds).compile = Returns.compile (m.asReturns ds) := by
  have rules : (m.asSource ds).Rules (fun _ => some .scalar) := fun _ _ => ⟨rfl,rfl⟩
  obtain ⟨s,h⟩ := (m.asSource ds).discovery.mpr ⟨_,rules⟩
  rw [Returns.Heads.Source.compile,h,Option.bind_some]
  rfl

theorem same_groups : (m.asReturns ds).groups = m.groups := rfl

theorem same_group (g r s) :
    Returns.GroupTyped ds (m.asReturns ds).defs g r s ↔
      GroupTyped m.defs g (Returns.scalars r) s := by
  have localEq :
      Returns.scalars (Returns.localUse ds (m.asReturns ds).defs g r s) =
      localUse m.defs g (Returns.scalars r) s := by
    funext i a b
    simp [Returns.scalars,Returns.localUse,Returns.matchesAt,asReturns,Returns.Term.place,
      Returns.Place.scalar,Returns.Place.row,Returns.Place.atPort,Returns.ports,localUse]
  unfold Returns.GroupTyped GroupTyped
  simp only [asReturns,Returns.Term.Check,RoleDemand.Scope.empty,and_true]
  unfold asReturns at localEq
  rw [localEq]
  rfl

def liftCalls (r : Accept) : Returns.Rel :=
  fun i k a b => k = .scalar ∧ r i a (b 0)

theorem lower_solution {r} (ok : (m.asReturns ds).Solution r) :
    m.Solution (Returns.scalars r) := by
  intro i mem
  obtain ⟨existsGroup,offers⟩ := ok i mem
  refine ⟨Exists.imp (fun _ => (m.same_group ds ..).mp) existsGroup,fun a b => ?_⟩
  change r i .scalar a (fun _ => b) ↔ _
  rw [offers]
  change (∃ s, Returns.GroupTyped ds (m.asReturns ds).defs (m.deps.members i) r s ∧ _) ↔ _
  simp only [m.same_group ds]
  simp [Returns.matchesAt,asReturns,Returns.Term.place,Returns.Place.scalar,Returns.ports,
    Returns.Place.row,Returns.Place.atPort]

theorem lift_solution {r} (ok : m.Solution r) :
    (m.asReturns ds).Solution (liftCalls r) := by
  intro i mem
  obtain ⟨existsGroup,offers⟩ := ok i mem
  have eq : Returns.scalars (liftCalls r) = r := by funext i a b; simp [Returns.scalars,liftCalls]
  have group (s) := (m.same_group ds (m.deps.members i) (liftCalls r) s).trans (by rw [eq])
  refine ⟨Exists.imp (fun _ => (group _).mpr) existsGroup,fun k a b => ?_⟩
  change liftCalls r i k a b ↔
    ∃ s, Returns.GroupTyped ds (m.asReturns ds).defs (m.deps.members i) (liftCalls r) s ∧ _
  simp only [group,liftCalls,offers]
  constructor
  · rintro ⟨rfl,s,typed,input,out⟩
    refine ⟨s,typed,rfl,input,fun j h => ?_⟩
    have index : j = 0 := List.mem_singleton.mp h
    subst j
    exact out
  · rintro ⟨s,typed,kind,input,out⟩
    change Returns.Kind.scalar = k at kind
    subst k
    exact ⟨rfl,s,typed,input,out 0 (Returns.zero_mem ..)⟩

theorem valid_returns :
    (m.asReturns ds).Valid ↔ m.Closed ∧ ∃ r, m.Solution r := by
  constructor
  · rintro ⟨closed,_,sol⟩; exact ⟨closed,_,m.lower_solution ds sol⟩
  · rintro ⟨closed,_,sol⟩; exact ⟨closed,_,m.lift_solution ds sol⟩

theorem supports_returns (i a) (b : Returns.Row) :
    (m.asReturns ds).Supports i .scalar a b ↔ m.Supports i a (b 0) := by
  constructor
  · rintro ⟨closed,mem,_,sol,use⟩
    refine ⟨closed,mem,_,m.lower_solution ds sol,?_⟩
    unfold Returns.scalars
    obtain ⟨s,ok,eq,arg,sub⟩ := ((sol i mem).2 _ _ _).mp use
    apply ((sol i mem).2 _ _ _).mpr
    refine ⟨s,ok,eq,arg,fun j m => ?_⟩
    have index : j = 0 := List.mem_singleton.mp m
    subst j
    exact sub 0 (Returns.zero_mem ..)
  · rintro ⟨closed,mem,_,sol,use⟩
    exact ⟨closed,mem,_,m.lift_solution ds sol,rfl,use⟩

theorem run_returns (depth) :
    Returns.scalarsOf (Returns.run (m.asReturns ds).defs depth) = run m.defs depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext i v
    change (Returns.next (eval (Returns.scalarsOf (Returns.run (m.asReturns ds).defs n))
      (fun _ => v) (m.defs i).body) (fun w => .ok (.scalar w))).unbox = _
    simp only [ih,run]
    cases eval (run m.defs n) (fun _ => v) (m.defs i).body <;> rfl

end Module

namespace Tail.Package
open Specialize (key)
variable {n : Nat} (p : Package n) (ds : Returns.Catalog)

/-- Feed the result of the same caller-side method selection into the
    tagged compiler. The catalog is arbitrary: old programs do not mention it. -/
def withReturns : Option Returns.Image :=
  p.resolve.bind fun c => Returns.compile ((p.lower c).asReturns ds)

def withHeads : Option Returns.Image :=
  p.resolve.bind fun c => ((p.lower c).asSource ds).compile

theorem same_image : p.withHeads ds = p.withReturns ds := by
  simp only [withHeads,withReturns,Module.compile_source]

theorem same_success :
    (∃ file, p.withReturns ds = some file) ↔ ∃ old, p.compile.packed = some old := by
  rw [p.success]
  cases eq : p.resolve with
  | none => simp [withReturns,Valid,← resolved,eq]
  | some c =>
    rw [withReturns,eq,Option.bind_some,Returns.Module.complete,Module.valid_returns]
    simp only [Valid,← resolved,eq,Option.some.injEq,exists_eq_left',closed_eq,solution_iff]

def Offered (i : Nat) (a : Base) (r : Ty Base) :=
  ∃ file e, p.withReturns ds = some file ∧ (Returns.load file).read (key i a) = some e ∧
    e.Offers .scalar (fun _ => r)

theorem principal_returns (i a r) : p.Offered ds i a r ↔ p.Supports i a r := by
  constructor
  · rintro ⟨file,e,compiled,hit,offers⟩
    obtain ⟨c,sel,built⟩ := Option.bind_eq_some_iff.mp compiled
    rw [p.supports_iff ((p.resolved c).mp sel),← Module.supports_returns _ ds i a (fun _ => r),
      Returns.Module.exact_entry _ built]
    exact ⟨e,hit,offers⟩
  · intro h
    have input := h
    obtain ⟨closed,_,c,chosen,rel,sol,_⟩ := input
    obtain ⟨file,ok⟩ := (p.same_success ds).mpr (p.success.mpr ⟨closed,c,chosen,rel,sol⟩)
    have built := ok
    rw [withReturns,(p.resolved c).mpr chosen,Option.bind_some] at built
    rw [p.supports_iff chosen,← Module.supports_returns _ ds i a (fun _ => r),
      Returns.Module.exact_entry _ built] at h
    obtain ⟨e,hit,offers⟩ := h
    exact ⟨file,e,ok,hit,offers⟩

theorem old_offered (i a) (r : Ty Base) :
    (∃ file e, p.compile.image = some file ∧ (Specialize.load file).read (key i a) = some e ∧
      ∀ k ∈ e.returns, r k) ↔ p.Offered ds i a r := by
  rw [p.principal_returns]
  constructor
  · rintro ⟨file,e,ok,hit,ty⟩
    exact (p.end_to_end.principal file ok i a e hit r).mpr ty
  · intro h
    obtain ⟨file,e,ok,hit⟩ := (p.end_to_end.complete i a).mpr ⟨_,h⟩
    exact ⟨file,e,ok,hit,(p.end_to_end.principal file ok i a e hit r).mp h⟩

theorem same_execution {old i a entry} (built : p.compile.image = some old)
    (hit : (Specialize.load old).read (key i a) = some entry) :
    ∃ file e, p.withReturns ds = some file ∧
      (Returns.load file).read (key i a) = some e ∧ e.kind = .scalar ∧
      (∀ k, e.row 0 k ↔ k ∈ entry.returns) ∧
      ∀ depth (v : Value), v.kind = a →
        (Returns.drive (Returns.load file) depth i v).unbox =
          Specialize.drive (Specialize.load old) depth (key i a) v := by
  have ok := (p.old_offered ds i a (fun k => k ∈ entry.returns)).mp
    ⟨old,entry,built,hit,fun _ m => m⟩
  obtain ⟨file,e,emitted,found,kind,sub⟩ := ok
  refine ⟨file,e,emitted,found,kind,fun k => ⟨sub 0 k,?_⟩,?_⟩
  · obtain ⟨c,sel,compiled⟩ := Option.bind_eq_some_iff.mp emitted
    have h : p.Supports i a (e.row 0) := by
      rw [p.supports_iff ((p.resolved c).mp sel),
        ← Module.supports_returns _ ds i a e.row,Returns.Module.exact_entry _ compiled]
      exact ⟨e,found,kind,fun _ _ => id⟩
    exact (p.end_to_end.principal old built i a entry hit (e.row 0)).mp h k
  · obtain ⟨c,sel,compiled⟩ := Option.bind_eq_some_iff.mp emitted
    intro depth v arg
    rw [← arg] at found
    rw [((Returns.Module.executes _ compiled depth v found).1)]
    change Returns.scalarsOf _ _ _ = _
    rw [Module.run_returns]
    exact ((p.selected ((p.resolved c).mp sel)).verified.execution
      old built i a entry hit depth v arg).1.symm

/-- One contract for both compilation paths. In particular, both may
    reject a module, or accept it and export no usable key. -/
structure Compatible (other : Option Returns.Image) : Prop where
  original : p.Guarantees p.compile
  sameImage : p.withHeads ds = other
  inferred : ∀ c, p.Selected c → ((p.lower c).asSource ds).Guarantees other
  tagged : ∀ c, p.Selected c → ((p.lower c).asReturns ds).Guarantees other
  success : (∃ image, other = some image) ↔ ∃ packed, p.compile.packed = some packed
  entries : ∀ i a (r : Ty Base),
    (∃ file e, p.compile.image = some file ∧ (Specialize.load file).read (key i a) = some e ∧
      ∀ k ∈ e.returns, r k) ↔
    ∃ file e, other = some file ∧ (Returns.load file).read (key i a) = some e ∧
      e.Offers .scalar (fun _ => r)
  execute : ∀ old i a entry, p.compile.image = some old →
    (Specialize.load old).read (key i a) = some entry →
    ∃ file e, other = some file ∧ (Returns.load file).read (key i a) = some e ∧
      e.kind = .scalar ∧ (∀ k, e.row 0 k ↔ k ∈ entry.returns) ∧
      ∀ depth (v : Value), v.kind = a →
        (Returns.drive (Returns.load file) depth i v).unbox =
          Specialize.drive (Specialize.load old) depth (key i a) v

theorem compatible : p.Compatible ds (p.withReturns ds) where
  original := p.end_to_end
  sameImage := p.same_image ds
  inferred := by
    intro c chosen
    rw [← p.same_image ds,withHeads,(p.resolved c).mpr chosen,Option.bind_some]
    exact Returns.Heads.Source.end_to_end _
  tagged := by
    intro c chosen
    rw [withReturns,(p.resolved c).mpr chosen,Option.bind_some]
    exact Returns.Module.end_to_end _
  success := p.same_success ds
  entries := p.old_offered ds
  execute := fun _ _ _ _ => p.same_execution ds

end Tail.Package
end Fresh.Interval.UnionFlow
