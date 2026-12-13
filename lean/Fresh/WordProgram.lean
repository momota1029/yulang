import Fresh.WordMachine

/-! Prepare every monomorphic entry after inference, preserving its key
    and signature. A saved global is intercepted before spending depth.
    Both the full image and the restricted startup image use this loader. -/
namespace Fresh.WordProgram
open Interval.UnionFlow Interval.UnionFlow.Returns
open Specialize (key)
open WordMachine (Tape prepare)

inductive Body where
  | scalar (e : Tape)
  | read (x : Place)
  | bind (x : Place) (a b : Body)
  | make (owner tag : Nat) (arg : Tape)
  | branch (c : Tape) (a b : Body)
  | jump (i : Nat) (arg : Tape)
  | cases (owner : Nat) (arms : Array Nat) (arg : Body)
  | abort (msg : Tape)

def lower : Block → Body
  | .scalar e => .scalar (prepare e)
  | .read x => .read x
  | .bind x a b => .bind x (lower a) (lower b)
  | .make o t e => .make o t (prepare e)
  | .branch c a b => .branch (prepare c) (lower a) (lower b)
  | .jump i e => .jump i (prepare e)
  | .cases o fs a => .cases o fs (lower a)
  | .abort e => .abort (prepare e)

def scalar (f : Exec) (s : Memory) (e : Tape) :=
  WordMachine.run (scalarsOf f) (projectStore s) e []

def execute (f : Exec) (s : Memory) : Body → Result
  | .scalar e => next (scalar f s e) fun v => .ok (.scalar v)
  | .read x => .ok (s x)
  | .bind x a b => (execute f s a).bind fun v => execute f (store s x v) b
  | .make o t e => next (scalar f s e) fun v => .ok (.tagged o t v)
  | .branch c a b => next (scalar f s c) (test (fun _ => execute f s a) (fun _ => execute f s b))
  | .jump i e => next (scalar f s e) (f i)
  | .cases o fs a => (execute f s a).bind (dispatch f o fs)
  | .abort e => next (scalar f s e) die

theorem lowered (f s b) : execute f s (lower b) = Returns.execute f s b := by
  induction b generalizing s <;>
    simp only [lower,execute,Returns.execute,scalar,chunk,WordMachine.prepared,List.map_nil, *]

def words : Body → Nat
  | .scalar e | .make _ _ e | .jump _ e | .abort e => 1 + WordMachine.words e
  | .read _ => 1
  | .bind _ a b => 1 + words a + words b
  | .branch c a b => 1 + WordMachine.words c + words a + words b
  | .cases _ fs a => 1 + fs.size + words a

theorem size (b) : words (lower b) ≤ b.words := by
  induction b with
  | scalar e | make _ _ e | jump _ e | abort e | branch e _ _ _ _ =>
    have := WordMachine.bounded e
    simp only [words,lower,Block.words]
    omega
  | _ => simp only [words,lower,Block.words]; omega

structure Instance where
  kind : Kind
  outputs : List (Nat × List Base)
  body : Body

def convert (e : Entry) : Instance := ⟨e.kind,e.outputs,lower e.body⟩
def row (e : Instance) : Row := fun j k => ∃ xs, (j,xs) ∈ e.outputs ∧ k ∈ xs
def offers (e : Instance) (k : Kind) (r : Row) := e.kind = k ∧ ∀ j, Interval.UnionFlow.Sub (row e j) (r j)
abbrev File := List (Nat × Instance)
abbrev Directory := Mono.Index Instance

def build (file : Image) : File := file.map fun (a,e) => (a,convert e)
def count (file : File) :=
  (file.map fun p => 1 + words p.2.body + (p.2.outputs.map fun c => 1 + c.2.length).sum).sum

theorem compact (file) : count (build file) ≤ imageWords file := by
  induction file with
  | nil => exact Nat.le_refl _
  | cons p file ih =>
    have := size p.2.body
    simp only [count,build,imageWords,List.map_cons,List.sum_cons,convert,Entry.words] at ih ⊢
    omega

def install : File → Directory
  | [] => .empty
  | (i,e)::xs => (install xs).write i e

theorem lookup (file i) :
    (install (build file)).read i = ((load file).read i).map convert := by
  induction file with
  | nil => rfl
  | cons p file ih =>
    obtain ⟨j,e⟩ := p
    rw [show build ((j,e)::file) = (j,convert e)::build file from rfl]
    simp only [load,install,Mono.Index.read_write,ih]
    split <;> rfl

def step (t : Directory) (f : Exec) : Exec := fun i v =>
  match t.read (key i v.kind) with
  | none => .stuck
  | some e => execute f (fun _ => .scalar v) e.body

theorem installed (file f) : step (install (build file)) f = Returns.step (load file) f := by
  funext i v
  simp only [step,lookup,Returns.step]
  cases (load file).read (key i v.kind) <;> simp only [Option.map,convert,lowered]

def vm (t : Directory) (wrap : Exec → Exec) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => step t (wrap (vm t wrap n))

theorem plain (file n) : vm (install (build file)) id n = Returns.drive (load file) n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [vm,ih,installed]; rfl

def loaded (file : File) (n : Nat) : Cells.Heap → Exec :=
  let t := install file
  fun h => vm t (Cells.intercept h) n

theorem globals (file n) : loaded (build file) n = Cells.loaded (load file) n := by
  funext h
  unfold loaded Cells.loaded
  induction n with
  | zero => rfl
  | succ _ ih => rw [vm,ih,installed]; rfl

/-- Graph volume counts the actual constraints assembled for each visited
    SCC, including the edges induced by shared role demands. Compilation
    stops charging after the first failing component. -/
structure Volume where
  inputs : Nat
  constraints : Nat
  edges : Nat

def volume (ds : Catalog) (d : Returns.Defs) (prev : Returns.Bank) : Groups → Volume
  | [] => ⟨0,0,0⟩
  | ids::rest =>
    let g := Returns.system ds d ids prev
    let tail : Volume := match (Returns.checkGroup ds d prev ids).1 with
      | none => ⟨0,0,0⟩
      | some b => volume ds d b rest
    ⟨ids.length + tail.inputs, weight g + tail.constraints, g.edges.length + tail.edges⟩

def width (gs : Groups) := gs.foldr (fun g w => max g.length w) 0

def Volume.cap (v : Volume) (w : Nat) :=
  v.inputs + atoms.length * v.constraints + w * v.edges

theorem work (ds d prev gs) (w : Nat) (limit : ∀ g ∈ gs, g.length ≤ w) :
    (Returns.measure ds d prev gs).pops ≤ (volume ds d prev gs).cap w := by
  apply Nat.le_trans (Returns.measured ..).2
  induction gs generalizing prev with
  | nil => simp [Returns.measure,volume,Volume.cap]
  | cons ids rest ih =>
    have m := Nat.mul_le_mul_right (Returns.system ds d ids prev).edges.length
      (limit ids (.head _))
    have tail := fun b => ih (prev := b) (fun g h => limit g (.tail _ h))
    simp only [Returns.measure,volume,Returns.checkGroup]
    split
    next valid =>
      let b := batch atoms (Returns.system ds d ids prev) (ids.map fun i => (d i).param)
      have bound := tail (fun i => if i ∈ ids then some ((d i).body.place.kind,
        fun j => b.scheme (d i).param ((d i).body.place.atPort j)) else prev i)
      simp only [b,Volume.cap,Nat.mul_add,Nat.mul_one] at bound ⊢
      omega
    next =>
      simp only [Volume.cap,Nat.add_zero,Nat.mul_add,Nat.mul_one]
      omega

theorem width_bound (gs : Groups) : ∀ g ∈ gs, g.length ≤ width gs := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    intro g h
    change g.length ≤ max a.length (width gs)
    cases h with
    | head => exact Nat.le_max_left ..
    | tail _ m => exact Nat.le_trans (ih _ m) (Nat.le_max_right ..)

variable {n : Nat} (p : Returns.Program n)

def compile := p.compile.map build
def boot (jobs : List Nat) := (p.boot jobs).map build

/-- The sum charges root scans, head worklist pops and trie probes,
    interval pops and the final instruction/metadata count. It deliberately
    excludes graph construction, parsing and arbitrary-precision bit cost. -/
def Budget (c : Tail.Choices n) (h : Heads.Env) (file : File) :=
  let s := p.lower c
  let q := s.problem
  let m := s.lower h
  let stats := Returns.measure m.catalog m.defs Returns.empty m.groups
  let v := volume m.catalog m.defs Returns.empty m.groups
  (p.routes.roots.map fun r => (p.routes.scan r).pops).sum +
    (q.run.pops + q.run.probes) + stats.pops + count file ≤
    (p.routes.roots.length + p.routes.graph.length) +
    (q.seeds.length + q.edges.length +
      (2 * Heads.sources q.edges + 3 * (Heads.weight q.seeds + Heads.destinations q.edges))) +
    v.cap (width m.groups) + s.limit h

theorem charged {file} (ok : compile p = some file) :
    ∃ c h, p.Selected c ∧ Heads.Least (p.lower c).Rules h ∧ Budget p c h file := by
  obtain ⟨raw,built,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨c,chosen,source⟩ := (p.built _).mp built
  have proof := p.end_to_end.inferred c chosen
  obtain ⟨_,_,h,least,small⟩ := proof.output raw built
  refine ⟨c,h,chosen,least,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p.end_to_end.visits c chosen)
    (Nat.add_le_add proof.cost.1 proof.cost.2)) (work _ _ _ _ _ (width_bound _)))
    (Nat.le_trans (compact raw) small)

theorem exported (out : Option Image) (i k a r) :
    (∃ file e, out = some file ∧ (load file).read (key i a) = some e ∧ e.Offers k r) ↔
    ∃ file e, out.map build = some file ∧
      (install file).read (key i a) = some e ∧ offers e k r := by
  constructor
  · rintro ⟨file,e,h,hit,use⟩
    exact ⟨build file,convert e,by rw [h]; rfl,by rw [lookup,hit]; rfl,use⟩
  · rintro ⟨file,e,h,hit,use⟩
    obtain ⟨raw,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [lookup] at hit
    obtain ⟨u,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨raw,u,ok,mem,use⟩

structure Verified (out : Option File) (startup : List Nat → Option File) : Prop where
  inference : p.Guarantees p.compile p.boot
  complete : (∃ file, out = some file) ↔ p.Valid
  principal : ∀ i k a r, p.Supports i k a r ↔ ∃ file e, out = some file ∧
    (install file).read (key i a) = some e ∧ offers e k r
  main : ∀ jobs k r, p.Together jobs k r ↔ ∃ file e, startup jobs = some file ∧
    (install file).read (Capture.addr 0) = some e ∧ offers e k r
  charged : ∀ file, out = some file →
    ∃ c h, p.Selected c ∧ Heads.Least (p.lower c).Rules h ∧ Budget p c h file
  execute : ∀ file, out = some file → ∃ c, p.Selected c ∧ ∀ i e d (v : Value),
    (install file).read (key i v.kind) = some e →
    let y := vm (install file) id d i v
    y = p.reference c [] .empty d i v ∧ y.Safe p.catalog e.kind (row e)
  initialized : ∀ jobs file, startup jobs = some file →
    ∃ c, p.Selected c ∧ ∀ i e d (v : Value), (install file).read (key i v.kind) = some e →
    let y := Cells.startup (loaded file d) i v .empty jobs
    y = Cells.startup (fun h => p.reference c jobs h d) i v .empty jobs ∧
      y.Safe p.catalog e.kind (row e)

theorem end_to_end : Verified p (compile p) (boot p) where
  inference := p.end_to_end
  complete := by
    rw [← p.complete]
    cases h : p.compile <;> simp [compile,h]
  principal := fun i k a r => (p.principal i k a r).trans (exported ..)
  main := fun jobs k r => (p.end_to_end.main jobs k r).trans
    (exported (p.boot jobs) 0 k .bool r)
  charged := fun _ => charged p
  execute := by
    intro file ok
    obtain ⟨raw,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨c,chosen,run⟩ := p.end_to_end.execute raw built
    refine ⟨c,chosen,?_⟩
    intro i e d v hit
    rw [lookup] at hit
    obtain ⟨u,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [plain]
    exact run i u d v mem
  initialized := by
    intro jobs file ok
    obtain ⟨raw,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨c,chosen,run⟩ := p.end_to_end.initialized jobs raw built
    refine ⟨c,chosen,?_⟩
    intro i e d v hit
    rw [lookup] at hit
    obtain ⟨u,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [globals]
    exact run i u d v mem

end Fresh.WordProgram
