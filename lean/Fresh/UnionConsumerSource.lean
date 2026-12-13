import Fresh.UnionConsumerPlan

/-! The source judgement uses a single solution of the entire recursive
    module. Each exported use gets its own assignment of enum parameters.
    Generalization is outside the component, never on a back edge. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Heads (Source Least)

structure Library where
  owner : Nat
  layout : Layout
  first : Array Nat
  plan : Plan
  file : Image

def Library.infer (l : Library) (xs : Args) : Report :=
  if xs.size = l.layout.arity then instantiate xs l.plan.cells else ⟨none,0,0⟩

def Library.Offers (l : Library) (xs : Args) (k : Kind) (r : Row) :=
  l.plan.kind = k ∧ ∃ t, (l.infer xs).masks = some t ∧ Contains t r

theorem Library.typed (l : Library) (xs k r) :
    l.Offers xs k r ↔ xs.size = l.layout.arity ∧ l.plan.Offers xs k r := by
  unfold Offers infer Plan.Offers
  split <;> simp [*]

namespace Definition
variable (d : Definition) (m : Source)

def Supports (xs : Args) (k : Kind) (r : Row) :=
  xs.size = (m.catalog d.owner).arity ∧
  (∀ w ∈ d.rows, w.2 ∈ m.names) ∧
  ∃ s rel, Least m.Rules s ∧ (m.lower s).Closed ∧ (m.lower s).Solution rel ∧
    d.Typed m.catalog (fun i => s (m.result i)) rel xs k r

def compile : Option Library :=
  m.discover.bind fun s =>
    (analyze (m.lower s)).bind fun b =>
      (d.prepare m.catalog (fun i => s (m.result i)) b).map fun p =>
        ⟨d.owner,m.catalog d.owner,d.first,p,build (m.lower s) b⟩

theorem sound {l xs k r} (ok : d.compile m = some l) (offer : l.Offers xs k r) :
    d.Supports m xs k r := by
  obtain ⟨s,h,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,a,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨p,ready,rfl⟩ := Option.map_eq_some_iff.mp last
  obtain ⟨size,typed⟩ := (Library.typed ..).mp offer
  have use := (d.prepared ..).mp ⟨p,ready,typed⟩
  obtain ⟨closed,_,sol⟩ := import_ok a
  refine ⟨size,?_,s,_,m.discovered h,closed,sol,use⟩
  intro w mem
  obtain ⟨_,_,_,hit,_⟩ := use.2.2 _ mem
  exact declared a hit

theorem complete {xs k r} (ok : d.Supports m xs k r) :
    ∃ l, d.compile m = some l ∧ l.Offers xs k r := by
  obtain ⟨size,decl,s,rel,least,closed,sol,len,choice,arms⟩ := ok
  obtain ⟨_,built⟩ := (m.lower s).complete.mpr ⟨closed,rel,sol⟩
  obtain ⟨b,a,_⟩ := Option.map_eq_some_iff.mp built
  have transfer : d.Typed m.catalog (fun i => s (m.result i)) (view m.catalog b) xs k r := by
    refine ⟨len,choice,fun w mem => ?_⟩
    obtain ⟨p,f,call⟩ := arms w mem
    rw [(m.lower s).unique closed sol (import_ok a).2.2 (decl w mem)] at call
    exact ⟨p,f,call⟩
  obtain ⟨p,selected,offered⟩ := (d.prepared ..).mpr transfer
  rw [compile,(m.canonical _).mpr least,Option.bind_some,a,Option.bind_some,selected,Option.map_some]
  exact ⟨_,rfl,(Library.typed ..).mpr ⟨size,offered⟩⟩

theorem principal (xs k r) :
    d.Supports m xs k r ↔ ∃ l, d.compile m = some l ∧ l.Offers xs k r :=
  ⟨d.complete m,fun ⟨_,ok,offer⟩ => d.sound m ok offer⟩

theorem image {l} (ok : d.compile m = some l) :
    m.compile = some l.file ∧ l.owner = d.owner ∧ l.layout = m.catalog d.owner ∧
    l.first = d.first ∧ l.layout.fields.size = l.first.size ∧
    l.plan.cells.length ≤ d.rows.length * (ports m.catalog l.plan.kind).length := by
  obtain ⟨s,h,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,a,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨p,ready,rfl⟩ := Option.map_eq_some_iff.mp last
  refine ⟨?_,rfl,rfl,rfl,?_,bounded ready⟩
  · rw [Heads.Source.compile,h,Option.bind_some,Returns.compile,a,Option.map_some]
  · simp only [prepare] at ready
    split at ready <;> first | assumption | contradiction

end Definition
end Fresh.Interval.UnionFlow.Returns.Consumer
