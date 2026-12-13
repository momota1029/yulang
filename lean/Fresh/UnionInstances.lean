import Fresh.UnionSimulation

/-! Materialize a finite program without retaining the typing relation,
    the source module or the bank. Reuse the scalar compiler's index for
    both lexical slots and the loadable entry table. -/
namespace Fresh.Interval.UnionFlow.Specialize
open Fresh.Mono (Index)

structure Entry where
  returns : List Base
  code : Code
  deriving Repr

abbrev Image := List (Nat × Entry)
abbrev Table := Index Entry

def start (d : Def) (a : Base) : Locals := Index.empty.write d.param (singleton a)

def instanceOf (b : Bank) (d : Defs) (i : Nat) (a : Base) : Option Entry :=
  let ty := (b i).bind fun q => enter q a
  ty.map fun t =>
    ⟨atoms.filter t,emit (plan b (start (d i) a) (d i).body).body .ret⟩

def requests (names : List Nat) := names.flatMap fun i => atoms.map (i,·)

def generate (b : Bank) (d : Defs) (xs : List (Nat × Base)) : Image :=
  xs.filterMap fun (i,a) => (instanceOf b d i a).map (key i a,·)

def load : Image → Table
  | [] => .empty
  | (k,e)::xs => (load xs).write k e

def build (m : Module) (b : Bank) :=
  generate b m.defs (requests m.names.eraseDups)

def analyze (m : Module) : Option Bank :=
  if m.deps.closed then infer m.defs empty m.groups else none

def compile (m : Module) : Option Image := (analyze m).map (build m)

theorem request_mem (ns i a) : (i,a) ∈ requests ns ↔ i ∈ ns := by
  simp [requests,all]

theorem fetch (b d xs i a) :
    (load (generate b d xs)).read (key i a) =
      if (i,a) ∈ xs then instanceOf b d i a else none := by
  induction xs with
  | nil => simp [load,generate]
  | cons x xs ih =>
    obtain ⟨j,c⟩ := x
    simp only [generate,List.filterMap_cons]
    unfold generate at ih
    cases eq : instanceOf b d j c with
    | none =>
      by_cases same : (i,a) = (j,c)
      · cases same; simp [ih,eq]
      · simp [ih,same]
    | some e =>
      by_cases same : (i,a) = (j,c)
      · cases same; simp [load,eq]
      · have ne : key i a ≠ key j c := fun h => same (by simp only [Prod.mk.injEq]; exact (key_eq ..).mp h)
        simp [load,ih,ne,same]

theorem lookup_entry (m b i a) :
    (load (build m b)).read (key i a) =
      if i ∈ m.names then instanceOf b m.defs i a else none := by
  simp only [build,fetch,request_mem,List.mem_eraseDups]

theorem import_ok {m b} (ok : analyze m = some b) :
    m.Closed ∧ infer m.defs empty m.groups = some b ∧ m.Solution (read b) := by
  unfold analyze at ok
  split at ok
  next closed =>
    have h := m.closed.mp closed
    exact ⟨h,ok,(m.solution h _).mpr ⟨(infer_exact ..).mp ⟨_,ok⟩,
      fun _ _ => congrFun (interface_exact ok) _⟩⟩
  contradiction

theorem assigned {d prev gs b i q} (ok : infer d prev gs = some b) (hit : b i = some q) :
    prev i = some q ∨ ∃ g ∈ gs, i ∈ g := by
  induction gs generalizing prev with
  | nil => cases ok; exact .inl hit
  | cons g rest ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    rcases ih tail with h|⟨s,mem,t⟩
    · by_cases m : i ∈ g
      · exact .inr ⟨g,.head _,m⟩
      · unfold inferGroup checkGroup at head
        simp only at head
        split at head
        · cases head; exact .inl (by simpa only [ite_eq_right m] using h)
        · contradiction
    · exact .inr ⟨s,.tail _ mem,t⟩

theorem declared {m b i q} (ok : analyze m = some b) (hit : b i = some q) :
    i ∈ m.names := by
  obtain ⟨closed,solved,_⟩ := import_ok ok
  rcases assigned solved hit with h|⟨g,mem,here⟩
  · contradiction
  rw [m.groups_eq,List.mem_reverse] at mem
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp mem
  have built := Scc.Program.scheduled ((Scc.Program.closed_exact _).mp (m.closed.mpr closed))
  exact (built.1.whole h here).2

end Fresh.Interval.UnionFlow.Specialize
