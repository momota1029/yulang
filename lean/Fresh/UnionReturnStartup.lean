import Fresh.UnionReturnPrivate

/-! Complete entry selection and execution for strict captured values.
    A program starts at entry 0. Any other public entry admitted by
    the emitted file can also be used, after the same initialization. -/
namespace Fresh.Interval.UnionFlow.Returns.Cells
open Heads (Source)
open Specialize (key)
open Capture (addr)

def finish (m : Module) (jobs : List Nat) (b : Bank) : Option Image :=
  let file := emitImage m jobs b
  let table := load file
  if (0::jobs).all (fun i => (table.read (addr i)).isSome) then some file else none

def prepare (m : Module) (jobs : List Nat) : Option Image :=
  if decide (0 ∉ jobs) && Capture.check m jobs &&
      m.names.all (fun i => calls jobs (m.defs i).body) then
    (analyze m).bind (finish m jobs)
  else none

def compile (p : Source) (jobs : List Nat) :=
  p.discover.bind fun s => prepare (p.lower s) jobs

def Available (m : Module) (jobs : List Nat) :=
  0 ∉ jobs ∧ Capture.Ordered m jobs ∧ Legal m jobs

def Supports (p : Source) (jobs : List Nat) (k : Kind) (r : Row) :=
  ∃ s, Heads.Least p.Rules s ∧ Available (p.lower s) jobs ∧
    (∀ j ∈ jobs, ∃ l u, (p.lower s).Supports j l .bool u) ∧
    (p.lower s).Supports 0 k .bool r

def Emitted (m : Module) (jobs : List Nat) (file : Image) :=
  Available m jobs ∧ ∃ b, analyze m = some b ∧ file = emitImage m jobs b ∧
    Present (load file) (0::jobs)

theorem prepared (m jobs file) : prepare m jobs = some file ↔ Emitted m jobs file := by
  have gate : (decide (0 ∉ jobs) && Capture.check m jobs &&
      m.names.all (fun i => calls jobs (m.defs i).body)) = true ↔ Available m jobs := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,Capture.checked,List.all_eq_true,
      Available,Legal,and_assoc]
  simp only [prepare,Emitted,← gate]
  split
  next avail =>
    simp only [avail,true_and,Option.bind_eq_some_iff]
    apply exists_congr
    intro b
    apply and_congr_right'
    simp only [finish,Present]
    split
    next has =>
      simp only [List.all_eq_true,Option.isSome_iff_exists] at has
      constructor
      · intro eq
        cases eq
        exact ⟨rfl,has⟩
      · exact fun h => congrArg some h.1.symm
    next missing =>
      simp only [List.all_eq_true,Option.isSome_iff_exists] at missing
      constructor
      · intro h; contradiction
      · rintro ⟨rfl,h⟩; contradiction
  next bad => simp only [bad,false_and,reduceCtorEq]

theorem compiled (p jobs file) :
    compile p jobs = some file ↔ ∃ s, Heads.Least p.Rules s ∧ Emitted (p.lower s) jobs file := by
  simp only [compile,Option.bind_eq_some_iff,Source.canonical,prepared]

variable {p : Source} {m : Module} {jobs : List Nat} {file : Image}

theorem exact_entry {b} (ok : analyze m = some b) (jobs i k a r) :
    Kept jobs i a ∧ m.Supports i k a r ↔
      ∃ e, (load (emitImage m jobs b)).read (key i a) = some e ∧ e.Offers k r := by
  have built : Returns.compile m = some (build m b) := by simp [Returns.compile,ok]
  rw [lookup,m.exact_entry built]
  by_cases keep : i ∉ jobs ∨ a = .bool <;> simp [Kept,keep]


theorem principal (out : Emitted m jobs file) (i k a r) :
    Kept jobs i a ∧ m.Supports i k a r ↔
      ∃ e, (load file).read (key i a) = some e ∧ e.Offers k r := by
  obtain ⟨_,b,ok,rfl,_⟩ := out
  exact exact_entry ok jobs i k a r

theorem complete (p jobs k r) :
    Supports p jobs k r ↔ ∃ file e, compile p jobs = some file ∧
      (load file).read (addr 0) = some e ∧ e.Offers k r := by
  constructor
  · rintro ⟨s,least,available,inits,main⟩
    obtain ⟨rel,sol,_⟩ := main.2.2
    obtain ⟨file,built⟩ := (p.lower s).complete.mpr ⟨main.1,rel,sol⟩
    obtain ⟨b,ok,rfl⟩ := Option.map_eq_some_iff.mp built
    obtain ⟨e,hit,offers⟩ := (exact_entry ok jobs 0 k .bool r).mp ⟨.inr rfl,main⟩
    refine ⟨_,e,(compiled ..).mpr ⟨s,least,available,b,ok,rfl,?_⟩,hit,offers⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | hj
    · exact ⟨e,hit⟩
    obtain ⟨l,u,h⟩ := inits j hj
    obtain ⟨f,found,_⟩ := (exact_entry ok jobs j l .bool u).mp ⟨.inr rfl,h⟩
    exact ⟨f,found⟩
  · rintro ⟨file,e,built,hit,offers⟩
    obtain ⟨s,least,out⟩ := (compiled ..).mp built
    refine ⟨s,least,out.1,?_,((principal out 0 k .bool r).mpr ⟨e,hit,offers⟩).2⟩
    intro j mem
    obtain ⟨_,_,_,present⟩ := out.2
    obtain ⟨f,h⟩ := present j (.tail _ mem)
    exact ⟨f.kind,f.row,((principal out j f.kind .bool f.row).mpr
      ⟨f,h,rfl,fun _ _ => id⟩).2⟩

theorem executes (built : compile p jobs = some file) {i e} (v : Value)
    (hit : (load file).read (key i v.kind) = some e) (n) :
    Agrees p.catalog e (startup (original p jobs n) i v .empty jobs)
      (startup (loaded (load file) n) i v .empty jobs) := by
  obtain ⟨s,least,⟨_,order,legal⟩,b,ok,rfl,has⟩ := (compiled ..).mp built
  rw [lookup] at hit
  split at hit
  next k =>
    rw [startup_eq legal b n k]
    apply sequence_match least.1 ok (by simp [Valid]) (fun j mem ne => False.elim (ne mem))
      order _ v hit n
    intro j mem
    obtain ⟨u,found⟩ := has j (.tail _ mem)
    rw [addr,lookup,ite_eq_left (Or.inr rfl)] at found
    exact ⟨u,found⟩
  contradiction


structure Guarantees (p : Source) (jobs : List Nat) (out : Option Image) : Prop where
  complete : ∀ k r, Supports p jobs k r ↔ ∃ file e, out = some file ∧
    (load file).read (addr 0) = some e ∧ e.Offers k r
  heads : ∀ s, p.discover = some s ↔ Heads.Least p.Rules s
  discovery : let q := p.problem
              q.run.pops ≤ q.seeds.length + q.edges.length ∧
              q.run.probes ≤ 2 * Heads.sources q.edges +
                3 * (Heads.weight q.seeds + Heads.destinations q.edges)
  bounds : ∀ s, p.discover = some s →
    let m := p.lower s
    let stats := measure m.catalog m.defs empty m.groups
    (Capture.sweep m [] jobs).2 ≤ Capture.roots m jobs + m.deps.calls.length ∧
    stats.bank = infer m.catalog m.defs empty m.groups ∧ stats.pops ≤ stats.limit
  methods : ∀ file, out = some file → p.Effects
  output : ∀ file, out = some file → p.Sized file ∧
    ∃ s, Heads.Least p.Rules s ∧ Available (p.lower s) jobs ∧ Present (load file) (0::jobs) ∧
      ∀ i k a r, Kept jobs i a ∧ (p.lower s).Supports i k a r ↔
        ∃ e, (load file).read (key i a) = some e ∧ e.Offers k r
  execute : ∀ file, out = some file → ∀ i e (v : Value),
    (load file).read (key i v.kind) = some e → ∀ n,
    Agrees p.catalog e (startup (original p jobs n) i v .empty jobs)
      (startup (loaded (load file) n) i v .empty jobs)

theorem end_to_end (p : Source) (jobs) : Guarantees p jobs (compile p jobs) where
  complete := complete p jobs
  heads := p.canonical
  discovery := p.end_to_end.cost
  bounds := fun s _ => ⟨Capture.cost (p.lower s) jobs,measured ..⟩
  methods := by
    intro file ok
    obtain ⟨_,_,_,_,analyzed,_⟩ := (compiled ..).mp ok
    exact Source.effects (import_ok analyzed).2.2
  output := by
    intro file built
    obtain ⟨s,least,out⟩ := (compiled ..).mp built
    obtain ⟨b,ok,rfl,has⟩ := out.2
    exact ⟨reduced least ok jobs,s,least,out.1,has,principal out⟩
  execute := fun _ ok _ _ => executes ok

end Fresh.Interval.UnionFlow.Returns.Cells
