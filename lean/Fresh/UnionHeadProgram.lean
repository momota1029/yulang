import Fresh.UnionHeadSize
import Fresh.UnionHeadEffects

/-! From the raw unary language to a finite loadable image. Head
    constraints and interval constraints have separate declarative
    specifications and separate cost accounts. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads
open Specialize (key)

theorem Raw.reorder (m : Source) (ns : List Nat) (s) (a : Raw) :
    a.lower m s = Raw.lower {m with names := ns} s a := by
  induction a <;> simp only [Raw.lower, *,Source.result]

namespace Source
variable (m : Source)

def Valid := ∃ s, Least m.Rules s ∧ (m.lower s).Valid

def Supports (i : Nat) (k : Kind) (a : Base) (r : Row) :=
  ∃ s, Least m.Rules s ∧ (m.lower s).Supports i k a r

def compile : Option Image := m.discover.bind fun s => Returns.compile (m.lower s)

def lookup (i : Nat) (a : Base) := m.compile.bind fun file => (load file).read (key i a)

theorem complete : (∃ file, m.compile = some file) ↔ m.Valid := by
  constructor
  · rintro ⟨file,ok⟩
    obtain ⟨s,sol,compiled⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨s,m.discovered sol,(m.lower s).complete.mp ⟨file,compiled⟩⟩
  · rintro ⟨s,least,valid⟩
    rw [compile,(m.canonical s).mpr least,Option.bind_some]
    exact (m.lower s).complete.mpr valid

theorem output {file} (ok : m.compile = some file) : m.Sized file := by
  obtain ⟨s,sol,built⟩ := Option.bind_eq_some_iff.mp ok
  exact m.size (m.discovered sol) built

theorem exact_lookup (i k a r) :
    m.Supports i k a r ↔ ∃ e, m.lookup i a = some e ∧ e.Offers k r := by
  constructor
  · rintro ⟨s,least,h⟩
    rw [lookup,compile,(m.canonical s).mpr least,Option.bind_some]
    exact ((m.lower s).lookup_exact ..).mp h
  · rintro ⟨e,hit,ty⟩
    obtain ⟨file,built,found⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨s,sol,ok⟩ := Option.bind_eq_some_iff.mp built
    exact ⟨s,m.discovered sol,((m.lower s).exact_entry ok ..).mpr ⟨e,found,ty⟩⟩

theorem executes {file} (built : m.compile = some file) {i e} (n) (v : Value)
    (hit : (load file).read (key i v.kind) = some e) :
    drive (load file) n i v = m.run n i v ∧
      (drive (load file) n i v).Safe m.catalog e.kind e.row := by
  obtain ⟨s,sol,ok⟩ := Option.bind_eq_some_iff.mp built
  have typed := ((m.lower s).exact_entry ok i e.kind v.kind e.row).mpr
    ⟨e,hit,rfl,fun _ _ => id⟩
  have valid := (m.lower s).complete.mp ⟨file,ok⟩
  rw [m.simulation (m.discovered sol).1 valid n i typed.2.1]
  exact (m.lower s).executes ok n v hit

theorem stable (ns : List Nat) (same : ∀ i, i ∈ m.names ↔ i ∈ ns) :
    m.compile.isSome = ({m with names := ns} : Source).compile.isSome ∧
    ∀ i a, m.lookup i a = ({m with names := ns} : Source).lookup i a := by
  have eq (s) : ({m with names := ns} : Source).lower s =
      {m.lower s with names := ns} := by
    unfold lower
    congr 1
    funext i
    dsimp only
    rw [Raw.reorder m ns]
  simp only [lookup,compile,← m.reorder ns same,eq]
  cases m.discover with
  | none => exact ⟨rfl,fun _ _ => rfl⟩
  | some s =>
    constructor
    · apply Bool.eq_iff_iff.mpr
      simp only [Option.bind_some,Option.isSome_iff_exists,Returns.Module.complete]
      exact Returns.Module.valid_congr same
    · exact Returns.Module.reorder same (m.lower s).defs m.catalog

structure Guarantees (out : Option Image) : Prop where
  discovery : ∀ s, m.discover = some s ↔ Least m.Rules s
  conflict : m.discover = none ↔ m.problem.Conflict
  cost : let p := m.problem
         p.run.pops ≤ p.seeds.length + p.edges.length ∧
         p.run.probes ≤ 2 * sources p.edges + 3 * (weight p.seeds + destinations p.edges)
  resolved : ∀ s, m.discover = some s → (m.lower s).Guarantees out
  complete : (∃ file, out = some file) ↔ m.Valid
  methods : ∀ file, out = some file → m.Effects
  output : ∀ file, out = some file → m.Sized file
  principal : ∀ i k a r, m.Supports i k a r ↔
    ∃ e, (out.bind fun file => (load file).read (key i a)) = some e ∧ e.Offers k r
  execute : ∀ file, out = some file → ∀ i e n (v : Value),
    (load file).read (key i v.kind) = some e →
    drive (load file) n i v = m.run n i v ∧
      (drive (load file) n i v).Safe m.catalog e.kind e.row
  stable : ∀ ns : List Nat, (∀ i, i ∈ m.names ↔ i ∈ ns) →
    out.isSome = ({m with names := ns} : Source).compile.isSome ∧
    ∀ i a, (out.bind fun file => (load file).read (key i a)) =
      ({m with names := ns} : Source).lookup i a

theorem end_to_end : m.Guarantees m.compile where
  discovery := m.canonical
  conflict := by simp [discover,m.problem.measured.1,m.problem.rejection]
  cost := m.problem.measured.2
  resolved := by
    intro s h
    rw [compile,h,Option.bind_some]
    exact (m.lower s).end_to_end
  complete := m.complete
  methods := by
    intro file ok
    obtain ⟨_,_,_,_,sol⟩ := m.complete.mp ⟨file,ok⟩
    exact Source.effects sol
  output := fun _ => m.output
  principal := m.exact_lookup
  execute := fun _ h _ _ => m.executes h
  stable := m.stable

end Source
end Fresh.Interval.UnionFlow.Returns.Heads
