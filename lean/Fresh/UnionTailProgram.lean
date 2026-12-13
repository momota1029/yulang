import Fresh.UnionTailRun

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
  selected : ∀ c, p.Selected c → Specialize.Guarantees (p.lower c) out
  complete : ∀ i a, (∃ file e, out.image = some file ∧ (load file).read (key i a) = some e) ↔
    ∃ r, p.Supports i a r
  principal : ∀ file, out.image = some file → ∀ i a e, (load file).read (key i a) = some e →
    ∀ r, p.Supports i a r ↔ ∀ k ∈ e.returns, r k
  execute : ∀ file, out.image = some file → ∀ i a e, (load file).read (key i a) = some e →
    ∃ c, p.Selected c ∧ ∀ depth (v : Value), v.kind = a →
      Specialize.drive (load file) depth (key i a) v = p.reference c depth i v ∧
      (Specialize.drive (load file) depth (key i a) v).Safe (fun k => k ∈ e.returns)
  visits : (p.roots.map fun r => (p.scan r).pops).sum ≤ p.roots.length * (1 + p.graph.length)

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

theorem end_to_end : p.Guarantees p.compile where
  success := p.success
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
    rw [p.simulation sel.1.1 cl ty depth i mem]
    exact verified.execution file ok i a e hit depth v arg
  visits := p.total_pops

end Fresh.Interval.UnionFlow.Tail.Package
