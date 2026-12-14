import Fresh.ScriptRowModules
import Fresh.ScriptDependencies

/-! §§2.4, 3.3, 3b.3, 4.3. The dependency graph of the pure unary
    interval fragment. An identifier in a key and a read of a value
    can have the same spelling. Only the latter creates a dependency. -/
namespace Fresh.ScriptReferences
open Effect.ScriptRows.Modules Interval Interval.Scc

/-- After recognizing call syntax, with the caller's argument and
    result terms. The lookup may still be ambiguous or fail. -/
structure Site where
  name : String
  ref : Ref
  arg : Named.Term
  out : Named.Term

inductive Body where
  | empty
  | use (site : Site)
  | both (a b : Body)
  | field (label : String) (rhs : Body)
  | bind (keys : List String) (rhs rest : Body)

/-- A shorthand field reads its own name. An ordinary colon
    application has a callee as well as an argument. -/
def pun (s : Site) := Body.field s.name (.use s)
def colon (s : Site) (arg : Body) := Body.both (.use s) arg

/-- A parameter's default is checked in the preceding environment.
    The new names are available to subsequent defaults and to the body. -/
def parameters : List (List String × Body) → Body → Body
  | [], b => b
  | (keys,rhs)::xs, b => .bind keys rhs (parameters xs b)

def Body.scan (bound : List String) : Body → List Site
  | .empty => []
  | .use s => match s.ref with
    | .lexical _ => if s.name ∈ bound then [] else [s]
    | .qualified .. => [s]
  | .both a b => a.scan bound ++ b.scan bound
  | .field _ rhs => rhs.scan bound
  | .bind keys rhs rest => rhs.scan bound ++ rest.scan (keys ++ bound)

def Site.External (s : Site) (bound : List String) : Prop :=
  match s.ref with
  | .lexical _ => s.name ∉ bound
  | .qualified .. => True

def Body.Free (bound : List String) (s : Site) : Body → Prop
  | .empty => False
  | .use t => s = t ∧ s.External bound
  | .both a b => a.Free bound s ∨ b.Free bound s
  | .field _ rhs => rhs.Free bound s
  | .bind keys rhs rest => rhs.Free bound s ∨ rest.Free (keys ++ bound) s

theorem scanned (e : Body) (bound : List String) (s : Site) :
    s ∈ e.scan bound ↔ e.Free bound s := by
  induction e generalizing bound with
  | use t =>
    simp only [Body.scan, Body.Free]
    have eq : s = t ∧ s.External bound ↔ s = t ∧ t.External bound := by
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    rw [eq]
    unfold Site.External
    cases t.ref with
    | qualified => simp
    | lexical => by_cases m : t.name ∈ bound <;> simp [m]
  | _ => simp [Body.scan, Body.Free, *]

theorem defaults (ps : List (List String × Body)) (body : Body) (s : Site) (env : List String) :
    s ∈ (parameters ps body).scan env ↔
      (∃ before keys rhs after, ps = before ++ (keys,rhs)::after ∧
        rhs.Free ((before.reverse.flatMap Prod.fst) ++ env) s) ∨
      body.Free ((ps.reverse.flatMap Prod.fst) ++ env) s := by
  induction ps generalizing env with
  | nil => simp [parameters,scanned]
  | cons a ps ih =>
    obtain ⟨keys,rhs⟩ := a
    rw [parameters,Body.scan,List.mem_append,scanned,ih]
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    rw [← or_assoc]
    apply or_congr_left
    constructor
    · rintro (here | ⟨pre,k,e,post,eq,m⟩)
      · exact ⟨[],keys,rhs,ps,rfl,here⟩
      · exact ⟨(keys,rhs)::pre,k,e,post,by simp [eq],by simpa using m⟩
    · rintro ⟨pre,k,e,post,eq,m⟩
      cases pre with
      | nil => cases eq; exact .inl m
      | cons x xs =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        exact .inr ⟨xs,k,e,post,tail,by simpa using m⟩

/-- Relabeling explicit keys alone has no effect on lexical reads.
    This statement concerns dependencies, not the record's value type. -/
def Body.relabel (f : String → String) : Body → Body
  | .empty => .empty
  | .use s => .use s
  | .both a b => .both (a.relabel f) (b.relabel f)
  | .field k rhs => .field (f k) (rhs.relabel f)
  | .bind keys rhs rest => .bind keys (rhs.relabel f) (rest.relabel f)

theorem labels (e : Body) (f : String → String) (env : List String) :
    (e.relabel f).scan env = e.scan env := by
  induction e generalizing env <;> simp [Body.relabel,Body.scan, *]

structure Source where
  code : List (Nat × Body)
  variance : Center.Declarations
  captured : List Nat
  arg : Nat → Named.Term
  bounds : Nat → Center.System

namespace Source
variable (p : Source)

def sites := p.code.flatMap fun (i,e) => (e.scan []).map fun s => (i,s)

def Reads (i : Nat) (s : Site) := ∃ e, (i,e) ∈ p.code ∧ e.Free [] s

theorem sites_exact (i : Nat) (s : Site) : (i,s) ∈ p.sites ↔ p.Reads i s := by
  simp [sites,Reads,scanned]
  constructor
  · rintro ⟨a,b,m,h,rfl⟩
    exact ⟨b,m,h⟩
  · rintro ⟨b,m,h⟩
    exact ⟨i,b,m,h,rfl⟩

def target (s : Site) : Option Nat :=
  match resolve s.ref with
  | .found i => some i
  | _ => none

theorem target_exact (s : Site) (i : Nat) : target s = some i ↔ Points i s.ref := by
  rw [← resolved]
  unfold target
  cases resolve s.ref <;> simp

def link (x : Nat × Site) : Option Call :=
  (target x.2).map fun d => ⟨x.1,d,x.2.arg,x.2.out⟩

def program : Program :=
  ⟨p.variance,p.code.map Prod.fst,p.captured,p.arg,p.bounds,p.sites.filterMap link⟩

def Uses (c : Call) := ∃ s, p.Reads c.caller s ∧ Points c.target s.ref ∧
  s.arg = c.arg ∧ s.out = c.out

theorem linked (c : Call) : c ∈ p.program.calls ↔ p.Uses c := by
  constructor
  · intro h
    obtain ⟨⟨i,s⟩,mem,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨s,(p.sites_exact i s).mp mem,(target_exact s j).mp found,rfl,rfl⟩
  · rcases c with ⟨i,j,a,b⟩
    rintro ⟨s,mem,found,rfl,rfl⟩
    exact List.mem_filterMap.mpr ⟨(i,s),(p.sites_exact i s).mpr mem,
      Option.map_eq_some_iff.mpr ⟨j,(target_exact s j).mpr found,rfl⟩⟩

def checked := p.sites.all fun x => (target x.2).isSome

def Resolved := ∀ i s, p.Reads i s → ∃ j, Points j s.ref

theorem checked_exact : p.checked = true ↔ p.Resolved := by
  simp [checked,List.all_eq_true,sites_exact,Option.isSome_iff_exists,target_exact,Resolved]

inductive Path (p : Source) (start : Nat) : Nat → Prop
  | refl : Path p start start
  | step {c : Call} : Path p start c.caller → p.Uses c → Path p start c.target

theorem path (i j : Nat) : Components.Path p.program.graph i j ↔ p.Path i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | next _ edge ih =>
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp edge
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .step ih ((p.linked c).mp mem)
  · intro h
    induction h with
    | refl => exact .refl
    | @step c _ edge ih => exact ih.next (List.mem_map.mpr ⟨c,(p.linked c).mpr edge,rfl⟩)

theorem members (i j : Nat) : j ∈ p.program.members i ↔
    j ∈ p.code.map Prod.fst ∧ p.Path i j ∧ p.Path j i := by
  rw [Program.members_exact,Program.Inside,path,path]
  rfl

theorem invariant (f : String → String) :
    ({p with code := p.code.map fun (i,e) => (i,e.relabel f)} : Source).program = p.program := by
  simp [program,sites,List.flatMap_map,Function.comp_def,labels]

end Source
end Fresh.ScriptReferences
