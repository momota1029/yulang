import Fresh.LinkedModel

/-!
Compute the exported schemes once for the whole closed program.
Instantiation requires neither the source bodies nor a method registry.
-/
namespace Fresh.BodySource.Program
open Deferred Fresh.Union RecBlock

structure Exports where
  entries : List (Nat × Form)
  deriving Repr

def names (p : Program) := (p.group.map Prod.fst).eraseDups

def tabulate {α : Type} (names : List Nat) (f : Nat → α) :=
  names.map fun i => (i,f i)

def exports (p : Program) (r : Report) : Exports := ⟨tabulate p.names (form r)⟩

def infer (p : Program) : Option Exports := p.resolve.map p.exports

def Exports.Binds (e : Exports) : Bindings :=
  fun i s => ∃ f x, e.entries.lookup i = some f ∧ s = f.specialize x

def Exports.Admits (e : Exports) (gs : List Goal) :=
  ∀ q ∈ gs, ∃ s, e.Binds q.1 s ∧ Below s.ty q.2

theorem names_exact (p : Program) (i) : i ∈ p.names ↔ p.block.Declared i := by
  rw [names,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨⟨_,b⟩,mem,rfl⟩
    exact ⟨b,mem⟩
  · rintro ⟨b,mem⟩
    exact ⟨(i,b),mem,rfl⟩

theorem tabulate_exact (ns : List Nat) {α : Type} (f : Nat → α) (i v) :
    (tabulate ns f).lookup i = some v ↔ i ∈ ns ∧ v = f i := by
  unfold tabulate
  letI : ReflBEq Nat := (inferInstance : LawfulBEq Nat).toReflBEq
  induction ns with
  | nil => simp
  | cons j ns ih =>
    rw [List.map_cons,List.lookup_cons,List.mem_cons]
    by_cases h : i = j
    · subst j
      simp [eq_comm]
    · simp [show (i == j) = false by simp [h],h,ih]

variable {p : Program} {r : Report} {e : Exports} {i : Nat} {s : Signature}

theorem binds_exact (p : Program) (r i s) :
    (p.exports r).Binds i s ↔ p.block.Declared i ∧ ∃ x, s = (form r i).specialize x := by
  simp only [Exports.Binds,exports,tabulate_exact,names_exact]
  constructor
  · rintro ⟨_,x,⟨dec,rfl⟩,eq⟩
    exact ⟨dec,x,eq⟩
  · rintro ⟨dec,x,eq⟩
    exact ⟨_,x,⟨dec,rfl⟩,eq⟩

theorem infer_exact (p : Program) (e) :
    p.infer = some e ↔ ∃ r, p.resolve = some r ∧ p.exports r = e :=
  Option.map_eq_some_iff

theorem rejection (p : Program) : p.infer = none ↔ ¬ p.Direct [] := by
  rw [← p.closed_exact]
  constructor
  · intro no c
    obtain ⟨r,h⟩ := c.resolved
    rw [infer,h] at no
    contradiction
  · intro fail
    cases h : p.resolve with
    | none => simp [infer,h]
    | some r => exact False.elim (fail ((p.resolve_exact _).mp h).2)

theorem binding_sound (h : p.infer = some e) (use : e.Binds i s) : p.Instance i s := by
  obtain ⟨r,ok,rfl⟩ := (p.infer_exact _).mp h
  obtain ⟨dec,x,rfl⟩ := (p.binds_exact _ _ _).mp use
  exact specialize_instance ok dec _

theorem binding_complete (h : p.infer = some e) (use : p.Instance i s) :
    ∃ z, e.Binds i z ∧ Below z.ty s.ty := by
  obtain ⟨r,ok,rfl⟩ := (p.infer_exact _).mp h
  obtain ⟨x,sub⟩ := covers ok use
  obtain ⟨_,atS⟩ := use
  exact ⟨_,(p.binds_exact _ _ _).mpr ⟨atS.declared,x,rfl⟩,sub⟩

theorem admits_exact (h : p.infer = some e) (gs) :
    e.Admits gs ↔ p.Direct gs := by
  constructor
  · intro all
    have c : p.Closed := by
      obtain ⟨r,ok,_⟩ := (p.infer_exact _).mp h
      exact ((p.resolve_exact _).mp ok).2
    refine ⟨c.1,((p.closed_exact).mp c).2.1,?_⟩
    intro q mem
    obtain ⟨s,bind,sub⟩ := all q mem
    exact ⟨s,binding_sound h bind,sub⟩
  · intro d q mem
    obtain ⟨s,use,le⟩ := d.2.2 q mem
    obtain ⟨z,bind,sub⟩ := binding_complete h use
    exact ⟨z,bind,fun a ha => sub a (le a ha)⟩

theorem principal (p : Program) (gs : List Goal) :
    (∃ e, p.infer = some e ∧ e.Admits gs) ↔ p.Direct gs := by
  constructor
  · rintro ⟨e,h,ok⟩
    exact (admits_exact h _).mp ok
  · intro d
    obtain ⟨r,h⟩ := d.closed.resolved
    have ok := (p.infer_exact _).mpr ⟨r,h,rfl⟩
    exact ⟨_,ok,(admits_exact ok _).mpr d⟩

end Fresh.BodySource.Program
