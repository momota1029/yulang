import Fresh.UnionProgramRun
import Fresh.UnionPrimitiveView
import Fresh.UnionProgramEntries

/-! Selection, heads, shared interval inference, entry generation and
    execution for a single set of names. In particular, a caller returning
    a tagged result can consume the computation of a recursive producer. -/
namespace Fresh.Interval.UnionFlow.Returns.Program
open Specialize (key)
open Capture (addr)
open Tail (Choices)
variable {n : Nat} (p : Program n)

theorem complete : (∃ file, p.compile = some file) ↔ p.Valid := by
  rw [p.valid_iff]
  constructor
  · rintro ⟨file,ok⟩
    obtain ⟨c,h,built⟩ := (p.built file).mp ok
    exact ⟨c,h,(p.lower c).complete.mp ⟨file,built⟩⟩
  · rintro ⟨c,h,valid⟩
    obtain ⟨file,ok⟩ := (p.lower c).complete.mpr valid
    exact ⟨file,(p.built file).mpr ⟨c,h,ok⟩⟩

theorem principal (i k a r) : p.Supports i k a r ↔
    ∃ file e, p.compile = some file ∧ (load file).read (key i a) = some e ∧ e.Offers k r := by
  rw [p.supports_iff]
  constructor
  · rintro ⟨c,sel,ty⟩
    obtain ⟨e,hit,out⟩ := ((p.lower c).exact_lookup ..).mp ty
    obtain ⟨file,ok,found⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨file,e,(p.built _).mpr ⟨c,sel,ok⟩,found,out⟩
  · rintro ⟨file,e,ok,hit,out⟩
    obtain ⟨c,sel,built⟩ := (p.built _).mp ok
    exact ⟨c,sel,((p.lower c).exact_lookup ..).mpr
      ⟨e,Option.bind_eq_some_iff.mpr ⟨file,built,hit⟩,out⟩⟩

theorem primitive (i k a r) (h : Lower r) : p.Supports i k a r ↔
    ∃ file e, p.compile = some file ∧ (load file).read (key i a) = some e ∧
      e.kind = k ∧ ∀ j, Sub (e.publicRow j) (r j) := by
  simp only [p.principal,Entry.external _ _ h]

theorem main (jobs k r) : p.Main jobs k r ↔
    ∃ file e, p.boot jobs = some file ∧ (load file).read (addr 0) = some e ∧ e.Offers k r := by
  rw [p.main_iff]
  constructor
  · rintro ⟨c,sel,ty⟩
    obtain ⟨file,e,ok,found,out⟩ := (Cells.complete ..).mp ty
    exact ⟨file,e,(p.started ..).mpr ⟨c,sel,ok⟩,found,out⟩
  · rintro ⟨file,e,ok,hit,out⟩
    obtain ⟨c,sel,built⟩ := (p.started ..).mp ok
    exact ⟨c,sel,(Cells.complete ..).mpr ⟨file,e,built,hit,out⟩⟩

private theorem empty (m : Heads.Source) (d) : Cells.source m [] .empty d = m.run d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have eq : Cells.fetch [] .empty (Cells.source m [] .empty d) = m.run d := by
      funext i v
      simp [Cells.fetch,ih]
    funext i v
    rw [Cells.source,Heads.Source.run,eq]

theorem executes {file c} (ok : p.compile = some file) (sel : p.Selected c)
    {i e} (d) (v : Value) (hit : (load file).read (key i v.kind) = some e) :
    drive (load file) d i v = p.reference c [] .empty d i v ∧
      (drive (load file) d i v).Safe p.catalog e.kind e.row := by
  obtain ⟨b,h,built⟩ := (p.built _).mp ok
  cases p.unique sel h
  have use := ((p.lower c).exact_lookup i e.kind v.kind e.row).mpr
    ⟨e,Option.bind_eq_some_iff.mpr ⟨_,built,hit⟩,rfl,fun _ _ => id⟩
  obtain ⟨s,_,valid⟩ := (p.lower c).complete.mp ⟨file,built⟩
  obtain ⟨_,_,_,mem,_⟩ := use
  rw [p.simulation c [] .empty sel valid d i mem,empty]
  exact (p.lower c).executes built d v hit

private theorem sequence {c jobs s} (sel : p.Selected c)
    (valid : ((p.lower c).lower s).Valid) (d i) (v : Value) (mem : i ∈ p.names)
    (h rest) (inside : ∀ j ∈ rest, j ∈ p.names) :
    Cells.startup (fun b => p.reference c jobs b d) i v h rest =
    Cells.startup (Cells.original (p.lower c) jobs d) i v h rest := by
  induction rest generalizing h with
  | nil => exact congrFun (p.simulation c jobs h sel valid d i mem) v
  | cons j js ih =>
    obtain ⟨m,tail⟩ := List.forall_mem_cons.mp inside
    rw [Cells.startup,Cells.startup,p.simulation c jobs h sel valid d j m]
    exact congrArg (Result.bind _) (funext fun x => ih _ tail)

theorem initialized {jobs file c} (ok : p.boot jobs = some file) (sel : p.Selected c)
    {i e} (d) (v : Value) (hit : (load file).read (key i v.kind) = some e) :
    Cells.Agrees p.catalog e (Cells.startup (fun h => p.reference c jobs h d) i v .empty jobs)
      (Cells.startup (Cells.loaded (load file) d) i v .empty jobs) := by
  obtain ⟨b,h,built⟩ := (p.started ..).mp ok
  cases p.unique sel h
  obtain ⟨s,_,out⟩ := (Cells.compiled ..).mp built
  have named (j : Nat) (a : Base) {f : Entry}
      (present : (load file).read (key j a) = some f) : j ∈ p.names :=
    ((Cells.principal out j f.kind a f.row).mpr ⟨f,present,rfl,fun _ _ => id⟩).2.2.1
  have mem := named i v.kind hit
  have inside : ∀ j ∈ jobs, j ∈ p.names := by
    obtain ⟨_,_,_,has⟩ := out.2
    intro j m
    obtain ⟨_,present⟩ := has j (.tail _ m)
    exact named j .bool present
  obtain ⟨_,b,check,_⟩ := out
  have valid : ((p.lower c).lower s).Valid := ⟨(import_ok check).1,_,(import_ok check).2.2⟩
  rw [p.sequence sel valid d i v mem _ jobs inside]
  exact Cells.executes built v hit d

theorem resolves_congr (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns) :
    (∃ c, p.resolve = some c) ↔ ∃ c, ({p with names := ns} : Program n).resolve = some c := by
  have split (q : Program n) : (∃ c, q.resolve = some c) ↔
      q.Accessible ∧ (∃ c, q.routes.resolve = some c) := by
    simp only [resolved,Selected,Tail.Package.resolved]
    exact ⟨fun ⟨c,h,k⟩ => ⟨h,c,k⟩,fun ⟨h,c,k⟩ => ⟨c,h,k⟩⟩
  rw [split,split,p.routes.resolves_congr ns same]
  simp only [Accessible,same]
  rfl

theorem stable (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns) :
    p.compile.isSome = ({p with names := ns} : Program n).compile.isSome ∧
    ∀ i a, (p.compile.bind fun file => (load file).read (key i a)) =
      (({p with names := ns} : Program n).compile.bind fun file => (load file).read (key i a)) := by
  cases x : p.resolve with
  | none =>
    have no : ({p with names := ns} : Program n).resolve = none := by
      cases y : ({p with names := ns} : Program n).resolve with
      | none => rfl
      | some c =>
        obtain ⟨_,h⟩ := (p.resolves_congr ns same).mpr ⟨c,y⟩
        rw [x] at h
        contradiction
    rw [compile,compile,x,no]
    exact ⟨rfl,fun _ _ => rfl⟩
  | some c =>
    obtain ⟨b,y⟩ := (p.resolves_congr ns same).mp ⟨c,x⟩
    have eq := p.routes.choices_eq ns same ((p.resolved c).mp x).2.2
      ((resolved _ b).mp y).2.2
    have body (t : Body n) : t.lower p.fuel b p.frames = t.lower p.fuel c p.frames := by
      cases t with
      | value => rfl
      | tail t => cases t <;> simp only [Body.lower,Tail.Part.lower,eq]
    have align : ({p with names := ns} : Program n).lower b =
        {p.lower c with names := ns} := by
      simp only [lower,body]
      rfl
    rw [compile,compile,x,y,Option.bind_some,Option.bind_some,align]
    exact (p.lower c).stable ns same

/-- The choices, least result heads and public relation are common
    to all entries and input types. Local interval witnesses may vary. -/
def Model (c : Choices n) (h : Heads.Env) (r : Rel) :=
  p.Selected c ∧ Heads.Least p.Rules h ∧ p.Closed ∧ p.Solution c h r

/-- One interval witness for the entire SCC, including every input
    and named output of every demand that contributed to this entry. -/
def Unified (c : Choices n) (h : Heads.Env) (r : Rel) (i k a u) :=
  let ids := p.deps.members i
  let w := p.demands
  ∃ s, p.Group c h ids r s ∧ p.InstanceAt h s i k a u ∧
    (∀ i j, RoleDemand.Related (RoleDemand.ties w.table (w.expanded ids) (w.labels ids)) i j →
      s i = s j) ∧
    ∀ x ∈ w.items ids, ∀ y ∈ w.items ids, x.key (w.labels ids) = y.key (w.labels ids) →
      RoleDemand.Fits s (s x.bound.center) y.bound

theorem unified {c h r} (m : p.Model c h r) {i} (mem : i ∈ p.names) (k a u) :
    r i k a u ↔ p.Unified c h r i k a u := by
  rw [(m.2.2.2 i mem).2]
  exact ⟨fun ⟨s,ok,ty⟩ => ⟨s,ok,ty,fun _ _ => p.demands.related _ ok.2,
      fun _ hit => p.demands.common _ ok.2 hit⟩,
    fun ⟨s,ok,ty,_⟩ => ⟨s,ok,ty⟩⟩

def BoundedDemands :=
  ∀ c h prev ids,
    let d := ((p.lower c).lower h).defs
    let original := collect p.catalog d (Returns.resolve d ids prev) ids
    let extra := p.demands.size ids
    let edges := original.edges.length + extra
    let xs := p.demands.expanded ids
    (RoleDemand.group p.demands.table xs).merges + (if xs = [] then 0 else 1) ≤ xs.length ∧
    (p.demands.graph ids).length ≤ extra ∧
    (checkGroup p.catalog d prev ids).2 ≤
      atoms.length * (original.seeds.length + original.bans.length + 2 * edges) + ids.length * (1 + edges)

theorem coherent {c b h g r t} (x : p.Model c h r) (y : p.Model b g t) :
    c = b ∧ h = g ∧ ∀ i ∈ p.names, r i = t i := by
  cases p.unique x.1 y.1
  cases Heads.unique x.2.1 y.2.1
  refine ⟨rfl,rfl,fun i mem => ?_⟩
  exact ((p.lower c).lower h).unique ((p.closed_iff c h).mpr x.2.2.1)
    ((p.solution_iff c x.2.1.1 _).mpr x.2.2.2) ((p.solution_iff c x.2.1.1 _).mpr y.2.2.2) mem

theorem shared {file} (ok : p.compile = some file) :
    ∃ c h r, p.Model c h r ∧ ∀ i k a u, (i ∈ p.names ∧ r i k (atom a) u) ↔
      ∃ e, (load file).read (key i a) = some e ∧ e.Offers k u := by
  obtain ⟨c,sel,h,least,closed,r,sol⟩ := p.complete.mp ⟨file,ok⟩
  have model : p.Model c h r := ⟨sel,least,closed,sol⟩
  refine ⟨c,h,r,model,fun i k a u => ?_⟩
  constructor
  · rintro ⟨mem,use⟩
    obtain ⟨f,e,built,hit,out⟩ := (p.principal i k a u).mp ⟨c,sel,h,least,closed,mem,r,sol,use⟩
    cases Option.some.inj (ok.symm.trans built)
    exact ⟨e,hit,out⟩
  · rintro ⟨e,hit,out⟩
    obtain ⟨b,pick,g,lg,cl,mem,t,ty,use⟩ := (p.principal i k a u).mpr ⟨file,e,ok,hit,out⟩
    have eq := (p.coherent model (b := b) (g := g) (t := t) ⟨pick,lg,cl,ty⟩).2.2 i mem
    exact ⟨mem,eq.symm ▸ use⟩

/-- Public and private images are characterized using the same
    selection, heads and source relation, for every initialization order.
    Each individual query still has its own SCC interval witness. -/
def Entries (c : Choices n) (h : Heads.Env) (r : Rel) (jobs : List Nat) (file : Image) :=
  ∀ i k a u, (Cells.Kept jobs i a ∧ i ∈ p.names ∧ p.Unified c h r i k (atom a) u) ↔
    ∃ e, (load file).read (key i a) = some e ∧ e.Offers k u

def Linked (full : Image) (booted : List Nat → Option Image) :=
  ∃ c h r, p.Model c h r ∧ p.routes.Methods c ∧ (p.lower c).Effects ∧
    p.Entries c h r [] full ∧
    ∀ jobs small, booted jobs = some small → Retains jobs full small ∧
      p.Entries c h r jobs small ∧
      ∀ i e d (v : Value), (load small).read (key i v.kind) = some e →
        Cells.Agrees p.catalog e (Cells.startup (fun b => p.reference c jobs b d) i v .empty jobs)
          (Cells.startup (Cells.loaded (load small) d) i v .empty jobs)

theorem linked {full} (ok : p.compile = some full) : p.Linked full p.boot := by
  obtain ⟨c,h,r,m,entries⟩ := p.shared ok
  have all (i k a u) : (i ∈ p.names ∧ p.Unified c h r i k (atom a) u) ↔
      ∃ e, (load full).read (key i a) = some e ∧ e.Offers k u := by
    rw [← entries]
    exact and_congr_right fun mem => (p.unified m mem ..).symm
  refine ⟨c,h,r,m,p.routes.methods m.1.2,
    Heads.Source.effects ((p.solution_iff c m.2.1.1 r).mpr m.2.2.2),?_,?_⟩
  · intro i k a u
    simpa only [Cells.Kept,List.not_mem_nil,not_false_eq_true,true_or,true_and] using all i k a u
  · intro jobs small built
    obtain ⟨file,same,_,_,ret⟩ := p.prune built
    cases Option.some.inj (same.symm.trans ok)
    refine ⟨ret,?_,fun _ _ d v => p.initialized built m.1 d v⟩
    intro i k a u
    rw [all]
    by_cases keep : i ∉ jobs ∨ a = .bool
    · simp only [Cells.Kept,keep,true_and,ret.entry,ite_true]
    simp only [Cells.Kept,keep,false_and,ret.entry,ite_false,reduceCtorEq,exists_false]

/-- Private initializers and the main entry use the same public relation.
    Each type is instantiated at the private Bool address. -/
def Together (jobs : List Nat) (k : Kind) (u : Row) :=
  p.Available jobs ∧ 0 ∈ p.names ∧ ∃ c h r, p.Model c h r ∧
    (∀ j ∈ jobs, j ∈ p.names ∧ ∃ l v, r j l (atom .bool) v) ∧ r 0 k (atom .bool) u

theorem together (jobs k u) : p.Together jobs k u ↔ p.Main jobs k u := by
  constructor
  · rintro ⟨avail,zero,c,h,r,⟨sel,least,cl,sol⟩,init,main⟩
    refine ⟨c,sel,h,least,avail,?_,cl,zero,r,sol,main⟩
    intro j m
    obtain ⟨mem,l,v,use⟩ := init j m
    exact ⟨l,v,cl,mem,r,sol,use⟩
  · rintro ⟨c,sel,h,least,avail,init,cl,zero,r,sol,main⟩
    have model : p.Model c h r := ⟨sel,least,cl,sol⟩
    refine ⟨avail,zero,c,h,r,model,?_,main⟩
    intro j m
    obtain ⟨l,v,_,mem,t,ty,use⟩ := init j m
    have eq := (p.coherent model (t := t) (b := c) (g := h) ⟨sel,least,cl,ty⟩).2.2 j mem
    exact ⟨mem,l,v,eq.symm ▸ use⟩

/-- The caller's machine budget affects execution only. In particular a
    timeout cannot remove or add an inferred result type. -/
theorem budget (f : Nat) :
    let q := {p with fuel := f}
    ((∃ file, p.compile = some file) ↔ ∃ file, q.compile = some file) ∧
    (∀ i k a r, p.Supports i k a r ↔ q.Supports i k a r) ∧
    (∀ jobs k r, p.Main jobs k r ↔ q.Main jobs k r) := by
  let q := {p with fuel := f}
  have same (rs c) : p.routes.Resolves rs c ↔ q.routes.Resolves rs c := by
    induction rs generalizing c with
    | nil => rfl
    | cons _ _ ih =>
      simp only [Tail.Package.Resolves,ih]
      rfl
  have selected (c) : p.Selected c ↔ q.Selected c :=
    and_congr Iff.rfl (and_congr Iff.rfl (same _ _))
  have order (js) : Capture.Ordered p js ↔ Capture.Ordered q js := by
    induction js with
    | nil => rfl
    | cons _ _ ih => exact and_congr Iff.rfl (and_congr Iff.rfl ih)
  have avail (js) : p.Available js ↔ q.Available js :=
    and_congr Iff.rfl (and_congr (order js) Iff.rfl)
  dsimp only
  rw [p.complete,q.complete]
  simp only [Valid,Supports,Main,selected,avail]
  exact ⟨Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

/-- A single choice for the whole program, including unused declarations,
    every exported input kind and the entire initialization sequence. -/
structure Guarantees (out : Option Image) (booted : List Nat → Option Image) : Prop where
  linked : ∀ file, out = some file → p.Linked file booted
  eligible : ∀ jobs, (∃ small, booted jobs = some small) ↔
    ∃ full, out = some full ∧ p.Available jobs ∧ Cells.Present (load full) (0::jobs)
  selection : ∀ c, p.resolve = some c ↔ p.Selected c
  methods : ∀ c, p.Selected c → p.routes.Methods c
  unified : ∀ {c h r}, p.Model c h r → ∀ i ∈ p.names, ∀ k a u,
    r i k a u ↔ p.Unified c h r i k a u
  demandWork : p.BoundedDemands
  coherent : ∀ {c b h g r t}, p.Model c h r → p.Model b g t →
    c = b ∧ h = g ∧ ∀ i ∈ p.names, r i = t i
  shared : ∀ file, out = some file → ∃ c h r, p.Model c h r ∧ ∀ i k a u,
    (i ∈ p.names ∧ r i k (atom a) u) ↔
      ∃ e, (load file).read (key i a) = some e ∧ e.Offers k u
  budget : ∀ f, let q := {p with fuel := f}
    ((∃ file, out = some file) ↔ ∃ file, q.compile = some file) ∧
    (∀ i k a r, p.Supports i k a r ↔ q.Supports i k a r) ∧
    (∀ jobs k r, p.Main jobs k r ↔ q.Main jobs k r)
  prerequisites : ∀ a, (walk (reverse p.roles.needs) []
    (p.roles.catalog.failures p.roles.needs a)).pops ≤ 2 * p.roles.needs.length
  visits : ∀ c, p.Selected c → (p.routes.roots.map fun r => (p.routes.scan r).pops).sum ≤
    p.routes.roots.length + p.routes.graph.length
  inferred : ∀ c, p.Selected c → (p.lower c).Guarantees out
  startup : ∀ c, p.Selected c → ∀ jobs, Cells.Guarantees (p.lower c) jobs (booted jobs)
  stable : ∀ ns : List Nat, (∀ i, i ∈ p.names ↔ i ∈ ns) →
    out.isSome = ({p with names := ns} : Program n).compile.isSome ∧
    ∀ i a, (out.bind fun file => (load file).read (key i a)) =
      (({p with names := ns} : Program n).compile.bind fun file => (load file).read (key i a))
  success : (∃ file, out = some file) ↔ p.Valid
  primitive : ∀ i k a r, Lower r → (p.Supports i k a r ↔
    ∃ file e, out = some file ∧ (load file).read (key i a) = some e ∧
      e.kind = k ∧ ∀ j, Sub (e.publicRow j) (r j))
  principal : ∀ i k a r, p.Supports i k a r ↔
    ∃ file e, out = some file ∧ (load file).read (key i a) = some e ∧ e.Offers k r
  together : ∀ jobs k r, p.Together jobs k r ↔ p.Main jobs k r
  main : ∀ jobs k r, p.Together jobs k r ↔
    ∃ file e, booted jobs = some file ∧ (load file).read (addr 0) = some e ∧ e.Offers k r
  execute : ∀ file, out = some file → ∃ c, p.Selected c ∧ ∀ i e d (v : Value),
    (load file).read (key i v.kind) = some e →
    drive (load file) d i v = p.reference c [] .empty d i v ∧
      (drive (load file) d i v).Safe p.catalog e.kind e.row
  initialized : ∀ jobs file, booted jobs = some file → ∃ c, p.Selected c ∧ ∀ i e d (v : Value),
    (load file).read (key i v.kind) = some e →
    Cells.Agrees p.catalog e (Cells.startup (fun h => p.reference c jobs h d) i v .empty jobs)
      (Cells.startup (Cells.loaded (load file) d) i v .empty jobs)

theorem end_to_end : p.Guarantees p.compile p.boot where
  linked := fun _ => p.linked
  eligible := p.eligible
  selection := p.resolved
  unified := fun m _ => p.unified m
  demandWork := fun c h prev ids =>
    ⟨RoleDemand.bound _ _,p.demands.graph_bound ids,
      role_work p.catalog ((p.lower c).lower h).defs prev ids⟩
  coherent := p.coherent
  shared := fun _ => p.shared
  budget := p.budget
  methods := fun _ h => p.routes.methods h.2
  prerequisites := p.routes.end_to_end.prerequisites
  visits := fun _ h => p.routes.end_to_end.scopedVisits h.2.1
  inferred := by
    intro c sel
    rw [compile,(p.resolved _).mpr sel,Option.bind_some]
    exact Heads.Source.end_to_end _
  startup := by
    intro c sel jobs
    rw [boot,(p.resolved _).mpr sel,Option.bind_some]
    exact Cells.end_to_end _ _
  stable := p.stable
  success := p.complete
  primitive := p.primitive
  principal := p.principal
  together := p.together
  main := fun jobs k r => (p.together jobs k r).trans (p.main jobs k r)
  execute := by
    intro file ok
    obtain ⟨c,sel,_⟩ := (p.built _).mp ok
    exact ⟨c,sel,fun _ _ => p.executes ok sel⟩
  initialized := by
    intro jobs file ok
    obtain ⟨c,sel,_⟩ := (p.started ..).mp ok
    exact ⟨c,sel,fun _ _ => p.initialized ok sel⟩

end Fresh.Interval.UnionFlow.Returns.Program
