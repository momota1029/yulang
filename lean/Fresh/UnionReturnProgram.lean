import Fresh.UnionReturnImage

/-! Public theorem for resolved scalar-input definitions with
    first-class, single-payload enum results. -/
namespace Fresh.Interval.UnionFlow.Returns
open Specialize (key)

structure Meter where
  bank : Option Bank
  pops : Nat
  limit : Nat

def measure (ds : Catalog) (d : Defs) (prev : Bank) : Groups → Meter
  | [] => ⟨some prev,0,0⟩
  | ids::rest =>
    let g := system ds d ids prev
    let batchResult := batch atoms g (ids.map fun i => (d i).param)
    let cap := atoms.length * weight g + ids.length * (1 + g.edges.length)
    if batchResult.check g then
      let b : Bank := fun i => if i ∈ ids then some ((d i).body.place.kind,
        fun j => batchResult.scheme (d i).param ((d i).body.place.atPort j)) else prev i
      let next := measure ds d b rest
      ⟨next.bank,batchResult.pops + next.pops,cap + next.limit⟩
    else ⟨none,batchResult.pops,cap⟩

theorem measured (ds d prev gs) :
    (measure ds d prev gs).bank = infer ds d prev gs ∧
    (measure ds d prev gs).pops ≤ (measure ds d prev gs).limit := by
  induction gs generalizing prev with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons ids rest ih =>
    have bound := work ds d prev ids
    rw [measure,infer,inferGroup,checkGroup]
    dsimp only
    split
    · exact ⟨(ih _).1,Nat.add_le_add bound (ih _).2⟩
    · exact ⟨rfl,bound⟩

namespace Module
variable (m : Module)

def Valid := m.Closed ∧ ∃ r, m.Solution r

theorem complete : (∃ file, compile m = some file) ↔ m.Valid := by
  constructor
  · rintro ⟨file,h⟩
    obtain ⟨b,ok,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(import_ok ok).1,_,(import_ok ok).2.2⟩
  · rintro ⟨closed,r,sol⟩
    obtain ⟨b,h⟩ := (infer_exact ..).mpr ((m.solution closed _).mp sol).1
    simp [compile,analyze,m.closed.mpr closed,h]

theorem exact_entry {file} (ok : compile m = some file) (i k a r) :
    m.Supports i k a r ↔
      ∃ e, (load file).read (key i a) = some e ∧ e.Offers k r := by
  obtain ⟨b,sol,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨closed,inf,_⟩ := import_ok sol
  rw [lookup_entry]
  by_cases mem : i ∈ m.names
  · rw [ite_eq_left mem,admitted,interface_exact inf,m.supports_iff closed mem]
    exact and_iff_right ((infer_exact ..).mp ⟨_,inf⟩)
  · simp [mem,Supports]

theorem executes {file} (ok : compile m = some file) {i e} (n) (v : Value)
    (hit : (load file).read (key i v.kind) = some e) :
    drive (load file) n i v = run m.defs n i v ∧
      (drive (load file) n i v).Safe m.catalog e.kind e.row := by
  obtain ⟨b,sol,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [lookup_entry] at hit
  split at hit
  next mem =>
    have use := (admitted _ _ _ _ _ e.kind e.row).mp ⟨e,hit,rfl,fun _ _ => id⟩
    have typed := safe sol n _ _ _ _ use v rfl
    refine ⟨?_,typed⟩
    exact (refines m b n i v).resolve_left fun bad => by rw [bad] at typed; exact typed
  contradiction

structure Guarantees (out : Option Image) : Prop where
  once : m.Closed → ∀ i ∈ m.names,
    (m.groups.filter fun xs => decide (i ∈ xs)).length = 1
  bounded : let meter := measure m.catalog m.defs empty m.groups
            meter.bank = infer m.catalog m.defs empty m.groups ∧ meter.pops ≤ meter.limit
  complete : (∃ file, out = some file) ↔ m.Valid
  unique : m.Closed → ∀ r t, m.Solution r → m.Solution t → ∀ i ∈ m.names, r i = t i
  principal : ∀ file, out = some file → ∀ i k a r, m.Supports i k a r ↔
    ∃ e, (load file).read (key i a) = some e ∧ e.Offers k r
  execute : ∀ file, out = some file → ∀ i e n (v : Value),
    (load file).read (key i v.kind) = some e →
    drive (load file) n i v = run m.defs n i v ∧
      (drive (load file) n i v).Safe m.catalog e.kind e.row

theorem end_to_end : m.Guarantees (compile m) where
  once := fun h _ => m.once h
  bounded := measured ..
  complete := m.complete
  unique := fun ok _ _ a b _ => m.unique ok a b
  principal := fun _ => m.exact_entry
  execute := fun _ ok _ _ => m.executes ok

end Module
end Fresh.Interval.UnionFlow.Returns
