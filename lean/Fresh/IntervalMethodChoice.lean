import Fresh.IntervalMethod

/-!
Selection is based on the least positive information. The reference
judgment quantifies over all closed sets, independently of the order in
which the solver encounters sites, calls and invariant comparisons.
-/
namespace Fresh.Interval.Method.Block
open Refine (I)

structure Closed (p : Block) (g : Constraints) : Prop where
  source : p.seed ⊆ g
  graph : ClosedGraph (nodes g) g
  agree : ∀ {x k a b}, p.variance k = .invariant →
    (x,I.field k a) ∈ g → (x,I.field k b) ∈ g → (I.field k a,I.field k b) ∈ g
  fire : ∀ s ∈ p.sites, ∀ m ∈ p.members, m.key = s.key → lower g s.recv m.owner →
    p.edges s m ⊆ g

def Head (p : Block) (i : Nat) (k : String) := ∀ g, p.Closed g → lower g i k

def Candidate (p : Block) (s : Site) (m : Member) :=
  m ∈ p.members ∧ m.key = s.key ∧ p.Head s.recv m.owner

def Picks (p : Block) (s : Site) (m : Member) :=
  p.Candidate s m ∧ ∀ n, p.Candidate s n → n = m

def Ready (p : Block) := ∀ s ∈ p.sites, ∃ m, p.Picks s m

variable {p : Block} {g : Constraints} {s : Site} {m : Member}

theorem closed (p : Block) : p.Closed p.discover := by
  have sub : nodes p.seed ⊆ p.rules.pool := fun _ h => List.mem_append_left _ h
  obtain ⟨base,cl,done⟩ := Policy.fixed p.rules sub
  refine ⟨base,cl,?_,?_⟩
  · intro x k a b inv l r
    exact done (List.mem_append_left _ ((agreements_exact _ _ _ _).mpr ⟨x,k,a,b,rfl,rfl,inv,l,r⟩))
  · intro site ms t mt key h e mem
    exact done (List.mem_append_right _ (List.mem_flatMap.mpr ⟨site,ms,
      List.mem_flatMap.mpr ⟨t,(possible_exact _ _ _ _).mpr ⟨mt,key,h⟩,mem⟩⟩))

theorem least (cl : p.Closed g) : p.discover ⊆ g := by
  apply Policy.least p.rules cl.graph _ cl.source
  rintro ⟨a,b⟩ mem
  rcases List.mem_append.mp mem with e | e
  · obtain ⟨_,_,_,_,rfl,rfl,h,l,r⟩ := (agreements_exact _ _ _ _).mp e
    exact cl.agree h l r
  · obtain ⟨site,ms,h⟩ := List.mem_flatMap.mp e
    obtain ⟨t,mt,h⟩ := List.mem_flatMap.mp h
    obtain ⟨decl,key,lo⟩ := (possible_exact _ _ _ _).mp mt
    exact cl.fire site ms t decl key lo h

theorem head_exact (p : Block) (i k) : lower p.discover i k ↔ p.Head i k := by
  constructor
  · rintro ⟨a,h⟩ g cl; exact ⟨a,least cl h⟩
  · exact fun h => h _ p.closed

theorem candidates_exact (p : Block) (s m) :
    m ∈ p.possible p.discover s ↔ p.Candidate s m := by
  rw [possible_exact,head_exact,Candidate]

def unique : List Member → Option Member
  | [] => none
  | x :: xs => if xs.all (fun y => decide (y = x)) then some x else none

def pick (p : Block) (s : Site) := unique (p.possible p.discover s)

theorem pick_exact (p : Block) (s m) : p.pick s = some m ↔ p.Picks s m := by
  simp only [pick,Picks,← candidates_exact]
  cases p.possible p.discover s with
  | nil => simp [unique]
  | cons a xs =>
    rw [unique]
    constructor
    · split
      · rename_i yes
        rintro eq
        cases eq
        exact ⟨List.mem_cons_self,fun n h => (List.mem_cons.mp h).elim id
          (fun h => of_decide_eq_true (List.all_eq_true.mp yes n h))⟩
      · intro h; contradiction
    · rintro ⟨_,one⟩
      obtain rfl := one a List.mem_cons_self
      rw [ite_eq_left (List.all_eq_true.mpr (fun n h => decide_eq_true
        (one n (List.mem_cons_of_mem _ h))))]

abbrev Plan := List (Site × Member)

def routes (p : Block) (g : Constraints) : Plan :=
  p.sites.flatMap fun s => (p.possible g s).map (s,·)

theorem route_exact (p : Block) (s m) :
    (s,m) ∈ p.routes p.discover ↔ s ∈ p.sites ∧ p.Candidate s m := by
  simp [routes,candidates_exact]

def ready (p : Block) (g : Constraints) :=
  p.sites.all fun s => (unique (p.possible g s)).isSome

theorem ready_exact (p : Block) : p.ready p.discover = true ↔ p.Ready := by
  simp only [ready,List.all_eq_true,Option.isSome_iff_exists,Ready,← pick_exact]
  rfl

theorem Ready.chosen (ok : p.Ready) (mem : s ∈ p.sites) (cand : p.Candidate s m) :
    p.Picks s m := by
  obtain ⟨n,h⟩ := ok s mem
  exact (h.2 m cand).symm ▸ h

theorem resolved (ok : p.Ready) (s m) :
    (s,m) ∈ p.routes p.discover ↔ s ∈ p.sites ∧ p.Picks s m := by
  rw [route_exact]
  exact ⟨fun ⟨ms,c⟩ => ⟨ms,ok.chosen ms c⟩,fun ⟨ms,h⟩ => ⟨ms,h.1⟩⟩

end Fresh.Interval.Method.Block
