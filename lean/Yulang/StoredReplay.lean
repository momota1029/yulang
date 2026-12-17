import Yulang.StoredDispatch

/-!
# Reconstructing stored closures from initializer syntax

This checker accepts resolved constructors, captured arguments of partial
applications, simple record and tuple binders, lists, lambdas and aliases.
It does not evaluate function bodies. Saturation fails closed. Neither the
runtime value nor the Rust slot routing table is an input to construction.

The frontend supplies syntax, pre-solve request identities by use site,
the remaining request identities and the grouping of those requests.
Typing the body of a function, choosing those groups and parsing source
bytes remain separate obligations.
-/
namespace Yulang.UnifiedInference.StoredReplay

open StoredDispatch
open GroupedDispatch (Slots Route capture invoke)
open Fresh (Base)

inductive Step where
  | field (name : String)
  | captured (name : String)
  | tuple (index : Nat)
  | item (index : Nat)
  | payload
  deriving DecidableEq

/-- The runtime dispatch tree ignores constructor shells, uses names for
both record fields and captures, and indices for tuples and lists. -/
inductive Key where
  | name (name : String)
  | index (index : Nat)
  deriving DecidableEq

def Step.key : Step → Option Key
  | .field x | .captured x => some (.name x)
  | .tuple i | .item i => some (.index i)
  | .payload => none

structure Location where
  path : List Step
  lambda : Bool
  origin : Nat
  applied : Nat
  deriving DecidableEq

abbrev RouteMap := List (Nat × Nat)
abbrev Request := Nat × Nat

/-- One entry per original slot. A non-method slot still occupies its
original position. A solved slot no longer occurs in the residual list. -/
structure Raw where
  opened : List (Nat × List (Option Request))
  remaining : List (Option Request)

/-- Independent inverse by declaration occurrence and output identity.
There is no first-formal table and no syntax stamp in the checker. -/
def Raw.route (r : Raw) (site : Nat) (old : Nat) : Option Nat := do
  let req ← (← r.opened.lookup site)[old]?.join
  r.remaining.idxOf? (some req)

def Raw.routes (r : Raw) (site : Nat) : RouteMap :=
  (List.range ((r.opened.lookup site).getD []).length).filterMap fun i =>
    (r.route site i).map (i, ·)

abbrev Groups := List (List Nat)

def regroup (gs : Groups) (i : Nat) : Option Nat :=
  gs.findIdx? (fun group => group.contains i)

def through (edges : RouteMap) (ρ : Nat → Option Nat) : RouteMap :=
  edges.filterMap fun (dst, src) => (ρ src).map (dst, ·)

structure Cell where
  loc : Location
  params : List String
  /-- A literal lambda has no intervening reference. -/
  slots : Option RouteMap

abbrev Cells := List Cell

inductive Value where
  | decl (lambda : Bool) (origin : Nat) (args : List String)
  | stored (cs : Cells)

abbrev Context := List (String × Value)

def reference (r : Raw) (site : Nat) : Value → Cells
  | .decl b origin args => [⟨⟨[],b,origin,0⟩,args,some (r.routes site)⟩]
  | .stored cs => cs.map fun c =>
      { c with slots := some (through (c.slots.getD []) (r.route site)) }

def under (step : Step) (cs : Cells) : Cells :=
  cs.map fun c => { c with loc.path := step :: c.loc.path }

inductive Term where
  | empty
  | ref (site : Nat) (name : String)
  | lambda (site : Nat) (args : List String)
  | apply (f x : Term)
  | field (name : String) (value tail : Term)
  | tuple (value tail : Term)
  | list (value tail : Term)
  | wrap (value : Term)

def enter (c : Cell) (args : List String) : Cell :=
  { c with params := args, loc.applied := c.loc.applied + 1 }

/-- The argument lives under the formal's name. The name comes from
the function declaration, never from inspecting a runtime closure. -/
def supply : Cells → Cells → Option Cells
  | c::xs, arg => match c.loc.path, c.params with
    | [], name::v::vs =>
      some (enter c (v::vs) :: (xs ++ under (.captured name) arg))
    | _, _ => none
  | [], _ => none

def combine (step : Step) (x y : Option Cells) : Option Cells := do
  return under step (← x) ++ (← y)

def build (env : Context) (raw : Raw) : Term → Nat → Option Cells
  | .empty, _ => some []
  | .ref site name, _ => (env.lookup name).map (reference raw site)
  | .lambda site args, _ => some [⟨⟨[],true,site,0⟩,args,none⟩]
  | .apply f x, _ => do supply (← build env raw f 0) (← build env raw x 0)
  | .field k x xs, _ => combine (.field k) (build env raw x 0) (build env raw xs 0)
  | .tuple x xs, i => combine (.tuple i) (build env raw x 0) (build env raw xs (i+1))
  | .list x xs, i => combine (.item i) (build env raw x 0) (build env raw xs (i+1))
  | .wrap x, _ => (build env raw x 0).map (under .payload)

inductive Pattern where
  | skip
  | name (key : String)
  | tuple (first rest : Pattern)
  | field (key : String) (first rest : Pattern)

def below (s : Step) (cs : Cells) : Cells :=
  cs.filterMap fun c => match c.loc.path with
    | [] => none
    | k::p => if k = s then some { c with loc.path := p } else none

def binders : Pattern → Cells → Nat → List (String × Cells)
  | .skip, _, _ => []
  | .name n, cs, _ => [(n,cs)]
  | .tuple first rest, cs, i =>
    binders first (below (.tuple i) cs) 0 ++ binders rest cs (i+1)
  | .field k first rest, cs, _ =>
    binders first (below (.field k) cs) 0 ++ binders rest cs 0

structure Binding where
  rhs : Term
  pattern : Pattern
  name : String
  raw : Raw
  groups : Groups

def Binding.quantify (b : Binding) (c : Cell) : Cell :=
  let slots := match c.slots with
    | some edges => through edges (regroup b.groups)
    | none =>
      match b.pattern with
      | .name _ => (List.range b.groups.length).map fun i => (i,i)
      | _ => through ((List.range b.raw.remaining.length).map fun i => (i,i)) (regroup b.groups)
  { c with slots := some slots }

def install (env : Context) (b : Binding) : Option Cells := do
  let cs ← build env b.raw b.rhs 0
  let body ← (binders b.pattern cs 0).lookup b.name
  return body.map b.quantify

inductive Command where
  | declare (name : String) (lambda : Bool) (origin : Nat) (params : List String)
  | store (b : Binding)
  | alias (name other : String)

def step (env : Context) : Command → Option Context
  | .declare n b i ps => some ((n, .decl b i ps)::env)
  | .store b => do return (b.name,.stored (← install env b))::env
  | .alias n src => do return (n,← env.lookup src)::env

def history (cmds : List Command) : Option Context :=
  cmds.foldlM step []

/-! A relational reading of the source. In particular, application uses
the declaration's next parameter and retains every previous capture. -/
inductive Places (env : Context) (raw : Raw) : Term → Nat → Cells → Prop where
  | empty : Places env raw .empty i []
  | load : env.lookup key = some val →
    Places env raw (.ref site key) i (reference raw site val)
  | lambda : Places env raw (.lambda site args) i [⟨⟨[],true,site,0⟩,args,none⟩]
  | app : Places env raw f 0 (c::cs) → Places env raw x 0 xs →
    c.loc.path = [] → c.params = name::v::vs →
    Places env raw (.apply f x) i (enter c (v::vs) :: (cs ++ under (.captured name) xs))
  | field : Places env raw x 0 a → Places env raw xs 0 b →
    Places env raw (.field k x xs) i (under (.field k) a ++ b)
  | tuple : Places env raw x 0 a → Places env raw xs (i+1) b →
    Places env raw (.tuple x xs) i (under (.tuple i) a ++ b)
  | list : Places env raw x 0 a → Places env raw xs (i+1) b →
    Places env raw (.list x xs) i (under (.item i) a ++ b)
  | wrap : Places env raw x 0 a → Places env raw (.wrap x) i (under .payload a)

variable {env : Context} {raw : Raw} {t : Term} {i : Nat} {cs : Cells}

theorem build_iff : build env raw t i = some cs ↔ Places env raw t i cs := by
  constructor
  · induction t generalizing cs i with
    | empty => simp only [build,Option.some.injEq]; rintro rfl; exact .empty
    | ref =>
      intro ok
      obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .load found
    | lambda => simp only [build,Option.some.injEq]; rintro rfl; exact .lambda
    | apply f x hf hx =>
      simp only [build,bind, Option.bind_eq_some_iff]
      rintro ⟨_ | ⟨c,rest⟩,fn,ys,arg,valid⟩
      · contradiction
      simp only [supply] at valid
      split at valid
      · rename_i name v vs root params
        cases valid
        exact .app (hf fn) (hx arg) root params
      · contradiction
    | field _ _ _ a b =>
      simp only [build,combine,bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
      rintro ⟨_,l,_,r,rfl⟩
      exact .field (a l) (b r)
    | tuple _ _ a b =>
      simp only [build,combine,bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
      rintro ⟨_,l,_,r,rfl⟩
      exact .tuple (a l) (b r)
    | list _ _ a b =>
      simp only [build,combine,bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
      rintro ⟨_,l,_,r,rfl⟩
      exact .list (a l) (b r)
    | wrap x ih =>
      intro ok
      obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .wrap (ih sub)
  · intro h
    induction h <;> simp_all [build,combine,supply]


deriving instance DecidableEq for Entry

def expected (cs : Cells) : Plan Key :=
  cs.flatMap fun c => (c.slots.getD []).map fun (dst,src) =>
    ⟨c.loc.path.filterMap Step.key,dst,src⟩

structure Observation where
  locations : List Location
  plan : Plan Key

/-- Runtime maps may be enumerated in any order. Do not drop an occurrence
or invent one, even if two projections originate in the same declaration. -/
def same {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  decide ((∀ x ∈ xs, x ∈ ys) ∧ ∀ y ∈ ys, y ∈ xs)

theorem same_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    same xs ys = true ↔ ∀ z, z ∈ xs ↔ z ∈ ys := by
  rw [same, decide_eq_true_eq]
  exact ⟨fun h z => ⟨h.1 z, h.2 z⟩,fun h => ⟨fun z => (h z).mp,fun z => (h z).mpr⟩⟩

def compareResult (cs : Cells) (o : Observation) : Bool :=
  same (cs.map Cell.loc) o.locations &&
  same (expected cs) o.plan &&
  decide ((o.plan.map (fun e => (e.path,e.old))).Nodup) &&
  decide ((o.locations.map Location.path).Nodup)

def check (before : List Command) (b : Binding) (o : Observation) : Bool :=
  match (history before).bind (install · b) with
  | none => false
  | some cs => compareResult cs o

/-- Characterization by judgments over the initializer. The two arguments
on the right of each iff are *independent observations* of the actual
closures and of the compiled transport table. -/
structure Matches (cs : Cells) (o : Observation) : Prop where
  location : ∀ loc, loc ∈ cs.map Cell.loc ↔ loc ∈ o.locations
  slot : ∀ e, e ∈ expected cs ↔ e ∈ o.plan
  unique : Unambiguous o.plan
  distinct : (o.locations.map Location.path).Nodup

variable {before : List Command} {b : Binding} {o : Observation}

theorem compare_iff : compareResult cs o = true ↔ Matches cs o := by
  simp only [compareResult, Bool.and_eq_true, same_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨l,s⟩,u⟩,d⟩ => ⟨l,s,u,d⟩,fun m => ⟨⟨⟨m.location,m.slot⟩,m.unique⟩,m.distinct⟩⟩

theorem check_iff : check before b o = true ↔
    ∃ env cs piece, history before = some env ∧ Places env b.raw b.rhs 0 cs ∧
      (binders b.pattern cs 0).lookup b.name = some piece ∧ Matches (piece.map b.quantify) o := by
  unfold check
  cases h : history before with
  | none => simp
  | some env =>
    simp only [Option.bind_some, install, bind, pure, ← build_iff]
    cases t : build env b.raw b.rhs 0 with
    | none => simp [t]
    | some cs =>
      cases v : (binders b.pattern cs 0).lookup b.name with
      | none => simp [t,v]
      | some body => simp [t,v,compare_iff]


theorem expected_entry (cs : Cells) (path : List Key) (dst src : Nat) :
    Entry.mk path dst src ∈ expected cs ↔
      ∃ c ∈ cs, c.loc.path.filterMap Step.key = path ∧ (dst,src) ∈ c.slots.getD [] := by
  rw [expected,List.mem_flatMap]
  constructor
  · rintro ⟨c,mem,hit⟩
    obtain ⟨⟨i,j⟩,slot,rfl,rfl,rfl⟩ := List.mem_map.mp hit
    exact ⟨c,mem,rfl,slot⟩
  · rintro ⟨c,mem,rfl,slot⟩
    exact ⟨c,mem,List.mem_map.mpr ⟨_,slot,rfl⟩⟩

/-- All initializer derivations have the same positions and routes. -/
theorem faithful (ok : check before b o = true) {piece : Cells}
    (steps : history before = some env) (placed : Places env b.raw b.rhs 0 cs)
    (bound : (binders b.pattern cs 0).lookup b.name = some piece) :
    Matches (piece.map b.quantify) o := by
  obtain ⟨env',cs',body,h,p,q,m⟩ := check_iff.mp ok
  cases Option.some.inj (steps.symm.trans h)
  cases Option.some.inj ((build_iff.mpr placed).symm.trans (build_iff.mpr p))
  cases Option.some.inj (bound.symm.trans q)
  exact m

/-- From a syntax derivation and an original destination, obtain the
corresponding *observed closure* and the dictionary delivered to it.
No path equality between frontend and runtime is assumed. -/
theorem deliver (ok : check before b o = true) {piece : Cells}
    (steps : history before = some env) (placed : Places env b.raw b.rhs 0 cs)
    (bound : (binders b.pattern cs 0).lookup b.name = some piece)
    {c : Cell} (mem : c ∈ piece) {dst src : Nat}
    (slot : (dst,src) ∈ (b.quantify c).slots.getD [])
    {start keys : Slots} {base : Base} (route : Route start i keys src)
    (selected : start i = some base) (fallback defaults : Slots) :
    c.loc ∈ o.locations ∧
    Route start i (invoke (capture keys (index o.plan (c.loc.path.filterMap Step.key)))
      fallback defaults) dst := by
  have m := faithful ok steps placed bound
  have element := List.mem_map_of_mem (f := b.quantify) mem
  have actual := (m.location _).mp (List.mem_map_of_mem (f := Cell.loc) element)
  refine ⟨actual, ?_⟩
  exact reopen m.unique ((m.slot _).mp ((expected_entry ..).mpr ⟨_,element,rfl,slot⟩))
    route selected fallback defaults

/-- Conversely every recorded edge must originate at such an occurrence,
including the case of two uses of the same declaration in different slots. -/
theorem origin (ok : check before b o = true) {path : List Key} {dst src : Nat}
    (entry : Entry.mk path dst src ∈ o.plan) :
    ∃ env cs piece c, history before = some env ∧ Places env b.raw b.rhs 0 cs ∧
      (binders b.pattern cs 0).lookup b.name = some piece ∧ c ∈ piece ∧
      c.loc ∈ o.locations ∧ c.loc.path.filterMap Step.key = path ∧
      (dst,src) ∈ (b.quantify c).slots.getD [] := by
  obtain ⟨ctx,component,bound,steps,placed,found,m⟩ := check_iff.mp ok
  obtain ⟨computed,mem,loc,slot⟩ := (expected_entry ..).mp ((m.slot _).mpr entry)
  have actual := (m.location _).mp (List.mem_map_of_mem (f := Cell.loc) mem)
  obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
  exact ⟨ctx,component,bound,c,steps,placed,found,member,actual,loc,slot⟩


private theorem first_iff {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (xs : List α) (a : α) (i : Nat) :
    xs.idxOf? a = some i ↔ xs[i]? = some a ∧ ∀ j, j < i → xs[j]? ≠ some a := by
  induction xs generalizing i with
  | nil =>
    rw [List.idxOf?_nil, List.getElem?_nil]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | cons x xs ih =>
    rw [List.idxOf?_cons]
    cases decEq x a with
    | isTrue h =>
      rw [ite_eq_left (beq_iff_eq.mpr h)]
      cases i with
      | zero => exact ⟨fun _ => ⟨congrArg some h, fun j hj => (Nat.not_lt_zero _ hj).elim⟩,
          fun _ => rfl⟩
      | succ i => exact ⟨fun z => (nomatch z), fun z =>
          (z.2 0 (Nat.zero_lt_succ i) (congrArg some h)).elim⟩
    | isFalse h =>
      rw [ite_eq_right (fun e => h (beq_iff_eq.mp e)), Option.map_eq_some_iff]
      constructor
      · rintro ⟨j,atJ,rfl⟩
        obtain ⟨head,tail⟩ := (ih _).mp atJ
        refine ⟨head,?_⟩
        rintro (_ | k) lt
        · exact fun eq => h (Option.some.inj eq)
        · exact tail k (Nat.lt_of_succ_lt_succ lt)
      · cases i with
        | zero => intro z; exact (h (Option.some.inj z.1)).elim
        | succ i =>
          rintro ⟨hit,first⟩
          exact ⟨i,(ih _).mpr ⟨hit,fun j hj => first (j+1) (Nat.succ_lt_succ hj)⟩,rfl⟩

/-- A route points to the *first* surviving request with exactly the
original output identity and method occurrence. It does not follow the
first remaining request of the same role or the same spelling. -/
theorem route_iff (r : Raw) (site old current : Nat) :
    r.route site old = some current ↔
    ∃ slots req, r.opened.lookup site = some slots ∧ slots[old]? = some (some req) ∧
      r.remaining[current]? = some (some req) ∧
      ∀ j, j < current → r.remaining[j]? ≠ some (some req) := by
  simp only [Raw.route, bind, Option.bind_eq_some_iff, first_iff]
  constructor
  · rintro ⟨slots,got,req,atSlot,origin⟩
    refine ⟨slots,req,got,?_,origin⟩
    cases h : slots[old]? with
    | none => simp [h] at atSlot
    | some v => simp [h] at atSlot; simp [atSlot]
  · rintro ⟨slots,req,lookup,atSlot,origin⟩
    exact ⟨slots,lookup,req,by simp [atSlot],origin⟩

theorem through_iff (edges : RouteMap) (ρ : Nat → Option Nat) (old current : Nat) :
    (old,current) ∈ through edges ρ ↔ ∃ i, (old,i) ∈ edges ∧ ρ i = some current := by
  rw [through, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,j⟩,mem,hit⟩
    obtain ⟨k,atK,rfl,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨j,mem,atK⟩
  · rintro ⟨i,mem,atI⟩
    exact ⟨_,mem,by simp [atI]⟩


/-! Splitting the simultaneous generalization of a product binding.

A negative leaf of one projection must not serve as a free input to
another. Record the value and row constraints as links, each raw role
request as a list of ports (including all associated rows), and the
ports exposed by each binder. The checker accepts a cut only if all
links stay in one part, all visible ports are owned by that binder, and
the *original* requests are partitioned exactly once. No hypothesis
about the existence, uniqueness, or totality of a dictionary is used. -/

structure Scope where
  exposed : List (Nat × List Nat)
  links : List (Nat × Nat)
  requests : List (List Nat)

structure Cut where
  marks : List (Option Nat)
  parts : List (Nat × List Nat)

def Cut.owner (p : Cut) (x : Nat) : Option Nat := p.marks[x]?.join

def Scope.args (s : Scope) (i : Nat) : List Nat := s.requests[i]?.getD []

structure Covers (s : Scope) (p : Cut) : Prop where
  labels : same (s.exposed.map Prod.fst) (p.parts.map Prod.fst) = true
  visible : ∀ b ∈ s.exposed, ∀ x ∈ b.2, p.owner x = some b.1
  closed : ∀ e ∈ s.links, p.owner e.1 = p.owner e.2
  complete : same (List.range s.requests.length) (p.parts.flatMap Prod.snd) = true
  unique : (p.parts.flatMap Prod.snd).Nodup
  localInputs : ∀ b ∈ p.parts, ∀ i ∈ b.2, ∀ x ∈ s.args i, p.owner x = some b.1

def checkCut (s : Scope) (p : Cut) : Bool :=
  same (s.exposed.map Prod.fst) (p.parts.map Prod.fst) &&
  decide (∀ b ∈ s.exposed, ∀ x ∈ b.2, p.owner x = some b.1) &&
  decide (∀ e ∈ s.links, p.owner e.1 = p.owner e.2) &&
  same (List.range s.requests.length) (p.parts.flatMap Prod.snd) &&
  decide ((p.parts.flatMap Prod.snd).Nodup) &&
  decide (∀ b ∈ p.parts, ∀ i ∈ b.2, ∀ x ∈ s.args i, p.owner x = some b.1)

variable {s : Scope} {p : Cut}

theorem cut_iff : checkCut s p = true ↔ Covers s p := by
  simp only [checkCut,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨l,v⟩,c⟩,e⟩,u⟩,i⟩ => ⟨l,v,c,e,u,i⟩,
    fun h => ⟨⟨⟨⟨⟨h.labels,h.visible⟩,h.closed⟩,h.complete⟩,h.unique⟩,h.localInputs⟩⟩

variable {α : Type}

abbrev Assignment (α : Type) := Nat → α
abbrev Pieces (α : Type) := Option Nat → Assignment α

def Cut.paste (p : Cut) (v : Pieces α) : Assignment α := fun x => v (p.owner x) x

def Solves (s : Scope) (link : Nat × Nat → α → α → Prop)
    (accept : Nat → List α → Prop) (v : Assignment α) : Prop :=
  (∀ e ∈ s.links, link e (v e.1) (v e.2)) ∧
  ∀ i ∈ List.range s.requests.length, accept i ((s.args i).map v)

/-- The component with no externally visible binder retains its links.
In particular a false ground restriction cannot be forgotten. -/
def SolvesParts (s : Scope) (p : Cut) (link : Nat × Nat → α → α → Prop)
    (accept : Nat → List α → Prop) (v : Pieces α) : Prop :=
  (∀ e ∈ s.links, link e (v (p.owner e.1) e.1) (v (p.owner e.1) e.2)) ∧
  ∀ b ∈ p.parts, ∀ i ∈ b.2, accept i ((s.args i).map (v (some b.1)))

theorem parts_iff (ok : checkCut s p = true) (link : Nat × Nat → α → α → Prop)
    (accept : Nat → List α → Prop) (v : Pieces α) :
    SolvesParts s p link accept v ↔ Solves s link accept (p.paste v) := by
  have h := cut_iff.mp ok
  have runs : ∀ b ∈ p.parts, ∀ i ∈ b.2,
      (s.args i).map (p.paste v) = (s.args i).map (v (some b.1)) := by
    intro b bound i part
    apply List.map_congr_left
    intro x mem
    simp [Cut.paste, h.localInputs b bound i part x mem]
  have all := (same_iff ..).mp h.complete
  constructor
  · rintro ⟨edges,items⟩
    constructor
    · intro e edge
      simp only [Cut.paste,← h.closed e edge]
      exact edges e edge
    · intro i idx
      obtain ⟨b,bound,part⟩ := List.mem_flatMap.mp ((all i).mp idx)
      rw [runs b bound i part]
      exact items b bound i part
  · rintro ⟨edges,items⟩
    constructor
    · intro e edge
      simpa only [Cut.paste,← h.closed e edge] using edges e edge
    · intro b bound i idx
      rw [← runs b bound i idx]
      exact items _ ((all i).mpr (List.mem_flatMap.mpr ⟨b,bound,idx⟩))

/-- The set of observable solutions is identical in both directions.
Every other variable is existentially quantified, including the labels
of associated outputs and the rows on a discarded part of a value. -/
theorem projection_iff (ok : checkCut s p = true) (link : Nat × Nat → α → α → Prop)
    (accept : Nat → List α → Prop) (wanted : Nat → Assignment α) :
    (∃ v, Solves s link accept v ∧
      ∀ b ∈ s.exposed, ∀ x ∈ b.2, v x = wanted b.1 x) ↔
    (∃ v, SolvesParts s p link accept v ∧
      ∀ b ∈ s.exposed, ∀ x ∈ b.2, v (some b.1) x = wanted b.1 x) := by
  constructor
  · rintro ⟨v,valid,visible⟩
    exact ⟨fun _ => v,(parts_iff ok link accept _).mpr valid,visible⟩
  · rintro ⟨v,valid,visible⟩
    refine ⟨p.paste v,(parts_iff ok link accept v).mp valid,?_⟩
    intro b mem x input
    simp [Cut.paste, (cut_iff.mp ok).visible b mem x input, visible b mem x input]

/-! Projecting a freshly instantiated value.

The visible coordinates can be any list, including two fields sharing a
variable. A constraint applies an arbitrary relation to a tuple of ports.
Ports may include receiver, associated result and latent rows. A map
between two schemes must send every constraint to an existing constraint
of the same identity, and fix the entire visible tuple. Maps both ways
give equality of the sets of projected solutions, even when they are
empty. The assignments to every other coordinate remain existential.

For a direct field of a fresh product the Rust sufficient condition uses
two maps. One sends each original port to the corresponding fresh port.
The reverse map uses visible constraints as witnesses for hidden copies
of the same constraints. No potential instance is presumed to exist. -/

namespace Projection

/-- Signature identity, *scoped* immutable dictionary table, method and
row parameters. Equal method text or equal role IDs alone are not enough. -/
abbrev Label := Nat × Nat × String × List Nat
abbrev Map := List (Nat × Nat)

structure Atom where
  label : Label
  /-- Source range identifies an occurrence for routing and diagnostics.
  It does not participate in looking up an instance in this table. -/
  site : Nat × Nat
  ports : List Nat
  deriving DecidableEq

structure System where
  visible : List Nat
  atoms : List Atom

def assign (m : Map) (i : Nat) : Nat := (m.lookup i).getD i

def rename (m : Map) (a : Atom) : Atom := {a with ports := a.ports.map (assign m)}

def embeds (s t : System) (m : Map) : Bool :=
  decide (s.visible.map (assign m) = t.visible ∧ ∀ a ∈ s.atoms,
    ∃ b ∈ t.atoms, b.label = a.label ∧ b.ports = a.ports.map (assign m))

def check (s t : System) (f g : Map) : Bool := embeds s t f && embeds t s g

def Models (s : System) (accept : Label → List α → Prop) (x : Assignment α)
    (visible : List α) := s.visible.map x = visible ∧
    ∀ a ∈ s.atoms, accept a.label (a.ports.map x)

variable {s t : System} {f g : Map} {accept : Label → List α → Prop}
    {x : Assignment α} {seen : List α}

theorem pull (ok : embeds s t f = true) (h : Models t accept x seen) :
    Models s accept (x ∘ assign f) seen := by
  obtain ⟨visible,atoms⟩ := of_decide_eq_true ok
  constructor
  · rw [← List.map_map,visible,h.1]
  · intro a mem
    obtain ⟨b,hb,label,ports⟩ := atoms a mem
    rw [← List.map_map, ← ports, ← label]
    exact h.2 _ hb

theorem solution_iff (ok : check s t f g = true) (accept : Label → List α → Prop)
    (seen : List α) :
    (∃ x, Models s accept x seen) ↔ ∃ y, Models t accept y seen := by
  obtain ⟨forward,backward⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨fun ⟨_,m⟩ => ⟨_,pull backward m⟩,fun ⟨_,m⟩ => ⟨_,pull forward m⟩⟩

/-- Independently opened uses may choose different substitutions,
different field positions and different associated rows. Only *visible*
coordinates can be related across uses by the surrounding expression. -/
theorem uses_iff {ι : Type} (old fresh : ι → System) (forward backward : ι → Map)
    (ok : ∀ i, check (old i) (fresh i) (forward i) (backward i) = true)
    (allow : ι → Label → List α → Prop) (context : (ι → List α) → Prop) :
    (∃ seen, ∃ env : ι → Assignment α, context seen ∧ ∀ i, Models (old i) (allow i) (env i) (seen i)) ↔
    (∃ seen, ∃ env : ι → Assignment α, context seen ∧ ∀ i, Models (fresh i) (allow i) (env i) (seen i)) := by
  constructor
  · rintro ⟨observed,env,c,h⟩
    exact ⟨observed,fun i => env i ∘ assign (backward i),c,fun i =>
      pull ((Bool.and_eq_true _ _).mp (ok i)).2 (h i)⟩
  · rintro ⟨observed,env,c,h⟩
    exact ⟨observed,fun i => env i ∘ assign (forward i),c,fun i =>
      pull ((Bool.and_eq_true _ _).mp (ok i)).1 (h i)⟩

/-- A stronger replay check for actual instantiations. Preserve every slot
and its ordinal, even if two copies have interchangeable witnesses. -/
def replay (s t : System) (f g : Map) : Bool :=
  check s t f g && decide (s.atoms.map (rename f) = t.atoms)

theorem emitted (ok : replay s t f g = true) (i : Nat) :
    check s t f g = true ∧ t.atoms[i]? = s.atoms[i]?.map (rename f) := by
  obtain ⟨valid,order⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨valid,by rw [← of_decide_eq_true order, List.getElem?_map]⟩

/-- An implementation can use source locations for diagnostics and
dispatch even though selecting a dictionary depends only on [Label] and
the substituted ports. Answers *and* their sites occur in the same order.
In particular, two identical methods at distinct positions do not become
a single occurrence when they use one existential input witness. -/
def observe (answer : Label → List α → β) (x : Assignment α) (a : Atom) : β × Nat × Nat :=
  (answer a.label (a.ports.map x), a.site)

theorem occurrences (ok : replay s t f g = true)
    (answer : Label → List α → β) (x : Assignment α) :
    t.atoms.map (observe answer x) = s.atoms.map (observe answer (x ∘ assign f)) := by
  have order := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
  rw [← order, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def, observe, rename]

/-! Isolated constraints after value forwarding.

A hidden receiver or answer can flow through auxiliary ports. Moving just
the request would be insufficient. Each edge must stay at its original
ends or both ends must be assigned the same witness. This covers ordinary
value subtyping and row inclusion. A transfer or an unresolved operation
which has no reflexivity law must instead be part of the visible context.
No order or monotonicity of dictionary selection is needed. -/

abbrev Links := List (Nat × Nat)

def stable (links : Links) (m : Map) : Bool :=
  decide (∀ e ∈ links, (assign m e.1 = e.1 ∧ assign m e.2 = e.2) ∨
    assign m e.1 = assign m e.2)

def diagonal (s t : System) (links : Links) (f g : Map) : Bool :=
  replay s t f g && stable links f && stable links g

def Links.Holds (links : Links) (step : Nat × Nat → α → α → Prop)
    (x : Assignment α) := ∀ e ∈ links, step e (x e.1) (x e.2)

theorem Links.subst {links : Links} (ok : stable links f = true)
    {step : Nat × Nat → α → α → Prop} (refl : ∀ e ∈ links, ∀ v, step e v v)
    (valid : Links.Holds links step x) :
    Links.Holds links step (x ∘ assign f) := by
  intro e h
  rcases of_decide_eq_true ok e h with ⟨a,b⟩ | same
  · simpa [Function.comp_def,a,b] using valid e h
  · simp only [Function.comp_apply,same]
    apply refl _ h

/-- Equality of projected solutions with the same ordered witnesses and
an arbitrary observation of the public parameters. This theorem makes no
assumption about which path the caller took to obtain the product. -/
theorem diagonal_iff {links : Links} (ok : diagonal s t links f g = true)
    (accept : Label → List α → Prop) (context : List α → Prop)
    (step : Nat × Nat → α → α → Prop) (refl : ∀ e ∈ links, ∀ v, step e v v) :
    (∃ x v, Models s accept x v ∧ context v ∧ Links.Holds links step x) ↔
    (∃ y v, Models t accept y v ∧ context v ∧ Links.Holds links step y) := by
  simp only [diagonal, replay, check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨forward,backward⟩,_⟩,sf⟩,sg⟩ := ok
  constructor
  · rintro ⟨x,v,m,c,h⟩
    exact ⟨_,v,pull backward m,c,Links.subst sg refl h⟩
  · rintro ⟨y,v,m,c,h⟩
    exact ⟨_,v,pull forward m,c,Links.subst sf refl h⟩

/-! Deciding *which* observations can be assigned a witness.

The checker takes edges of a spanning forest in children-before-parent
order. No traversal order is prescribed. Each edge must come from the
original inclusion graph. The second test checks every inclusion in that
graph, including edges the traversal did not take. -/
namespace Selection

inductive Connected (es : Links) : Nat → Nat → Prop where
  | refl (i : Nat) : Connected es i i
  | edge {i j} : (i,j) ∈ es → Connected es i j
  | symm {i j} : Connected es i j → Connected es j i
  | trans {i j k} : Connected es i j → Connected es j k → Connected es i k

def root (forest : Links) (i : Nat) : Nat :=
  forest.foldl (fun j p => if j = p.1 then p.2 else j) i

def spanning (es forest : Links) : Bool :=
  decide ((∀ p ∈ forest, p ∈ es ∨ p.swap ∈ es) ∧
    ∀ e ∈ es, root forest e.1 = root forest e.2)

variable {es forest : Links}

theorem to_root (ok : ∀ p ∈ forest, p ∈ es ∨ p.swap ∈ es) (i) :
    Connected es i (root forest i) := by
  induction forest generalizing i with
  | nil => exact .refl _
  | cons e edges ih =>
    have rest := ih (fun p h => ok p (List.mem_cons_of_mem _ h))
    unfold root
    rw [List.foldl_cons]
    split
    · subst i
      apply Connected.trans _ (rest e.2)
      rcases ok e (by simp) with h|h
      · exact .edge h
      · exact .symm (.edge h)
    · exact rest i

theorem same_iff (ok : spanning es forest = true) (i j) :
    root forest i = root forest j ↔ Connected es i j := by
  obtain ⟨tree,cover⟩ := of_decide_eq_true ok
  constructor
  · intro eq
    have h := to_root tree i
    rw [eq] at h
    exact .trans h (.symm (to_root tree j))
  · intro h
    induction h with
    | refl => rfl
    | edge h => exact cover _ h
    | symm _ ih => exact ih.symm
    | trans _ _ x y => exact x.trans y

/-- A relational filter, retaining multiplicity and order. -/
inductive Selects (p : Nat → Prop) : List Nat → List Nat → Prop where
  | nil : Selects p [] []
  | keep {x xs ys} : p x → Selects p xs ys → Selects p (x::xs) (x::ys)
  | drop {x xs ys} : ¬ p x → Selects p xs ys → Selects p (x::xs) ys

theorem selects_iff {p : Nat → Prop} {test : Nat → Bool}
    (ok : ∀ i, test i = true ↔ p i) (xs ys : List Nat) :
    Selects p xs ys ↔ xs.filter test = ys := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep hx _ ih => simp [(ok _).mpr hx, ih]
    | drop hx _ ih => simp [mt (ok _).mp hx, ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · exact .keep ((ok _).mp (by assumption)) ih
      · exact .drop (mt (ok _).mpr (by assumption)) ih

def Observed (s : System) (es : Links) (p : Nat) : Prop :=
  (∃ v ∈ s.visible, Connected es p v) ∨
    ∃ x y xs, Selects (Connected es p) (s.atoms.flatMap Atom.ports) (x :: y :: xs)

def observed (s : System) (forest : Links) (p : Nat) : Bool :=
  let same v := decide (root forest p = root forest v)
  s.visible.any same || decide (((s.atoms.flatMap Atom.ports).filter same).length ≥ 2)

theorem observed_iff (ok : spanning es forest = true) (s : System) (p : Nat) :
    observed s forest p = true ↔ Observed s es p := by
  let eq v := decide (root forest p = root forest v)
  have test : ∀ i, eq i = true ↔ Connected es p i := fun i =>
    decide_eq_true_iff.trans (same_iff ok _ _)
  unfold observed Observed
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_iff, selects_iff test]
  apply or_congr
  · simp only [same_iff ok]
  · generalize (s.atoms.flatMap Atom.ports).filter eq = xs
    cases xs with
    | nil => simp
    | cons a as => cases as <;> simp

def Active (s : System) (es : Links) (i : Nat) : Prop :=
  ∃ atom, s.atoms[i]? = some atom ∧ ∃ p ∈ atom.ports, Observed s es p

def active (s : System) (forest : Links) (i : Nat) : Bool :=
  s.atoms[i]?.any (fun a => a.ports.any (observed s forest))

theorem active_iff (ok : spanning es forest = true) (s : System) (i : Nat) :
    active s forest i = true ↔ Active s es i := by
  unfold active Active
  cases s.atoms[i]? <;> simp [List.any_eq_true, observed_iff ok]

inductive Decision where
  | blocked
  | none
  | only (who : Nat)
  | many
  deriving DecidableEq

def Result (s : System) (es : Links) (eligible : Bool) (group : List Nat) :
    Decision → Prop
  | .blocked => eligible = false
  | .none => eligible = true ∧ Selects (Active s es) group []
  | .only i => eligible = true ∧ Selects (Active s es) group [i]
  | .many => eligible = true ∧ ∃ i j rest, Selects (Active s es) group (i::j::rest)

def choose (s : System) (forest : Links) (eligible : Bool) (group : List Nat) : Decision :=
  if !eligible then .blocked else
    match group.filter (active s forest) with
    | [] => .none
    | [i] => .only i
    | _ => .many

theorem choose_iff (ok : spanning es forest = true) (s : System)
    (eligible : Bool) (group : List Nat) (d : Decision) :
    choose s forest eligible group = d ↔ Result s es eligible group d := by
  unfold choose
  cases eligible
  · cases d <;> simp [Result]
  · cases d <;> simp only [Result, selects_iff (active_iff ok s)] <;>
      generalize group.filter (active s forest) = xs <;>
      cases xs with
      | nil => simp
      | cons a as => cases as <;> simp

/-- Every coordinate of every other demand is private. This covers
dependencies through any number of copied values, including paths that
alternate the direction of inclusion. -/
theorem isolated {s : System} {group : List Nat} {enabled : Bool} {i j p : Nat} {a : Atom}
    (ok : spanning es forest = true) (selected : choose s forest enabled group = .only i)
    (member : j ∈ group) (other : j ≠ i) (atom : s.atoms[j]? = some a) (port : p ∈ a.ports) :
    ¬ Observed s es p := by
  have kept := (selects_iff (active_iff ok s) group [i]).mp
    ((choose_iff ok _ _ _ _).mp selected).2
  intro visible
  have used := (active_iff ok s j).mpr ⟨a,atom,p,port,visible⟩
  have mem : j ∈ group.filter (active s forest) := List.mem_filter.mpr ⟨member,used⟩
  rw [kept] at mem
  exact other (List.mem_singleton.mp mem)

/-- A simultaneous substitution can choose a different witness for each
neutral component. Unassigned components keep all original ports. -/
theorem stable_of_components (ok : spanning es forest = true)
    (targets : Nat → Option Nat)
    (promote : ∀ i, assign f i = (targets (root forest i)).getD i) :
    stable es f = true := by
  apply decide_eq_true
  intro e he
  have eq := (same_iff ok e.1 e.2).mpr (.edge he)
  rw [promote,promote,eq]
  cases targets (root forest e.2) <;> simp

/-- The counts are obstructions measured in the original, unspecialized
graph. For instance, the solver must have left its speculative phase,
and all weak captures and non-reflexive transfers must be absent. -/
def assess (s : System) (es forest : Links) (obstacles group : List Nat) (d : Decision) : Bool :=
  let ready := obstacles.all (· == 0)
  (!ready || spanning es forest) && decide (choose s forest ready group = d)

theorem assess_iff (s : System) (es forest : Links) (obstacles group : List Nat) (d : Decision) :
    assess s es forest obstacles group d = true ↔
      ((∀ n ∈ obstacles, n = 0) → spanning es forest = true) ∧
      Result s es (obstacles.all (· == 0)) group d := by
  have ready : (∀ n ∈ obstacles, n = 0) ↔ obstacles.all (· == 0) = true := by
    simp [List.all_eq_true]
  rw [ready]
  unfold assess
  cases obstacles.all (· == 0)
  · cases d <;> simp [choose,Result]
  · simp only [true_implies, Bool.not_true,Bool.false_or, Bool.and_eq_true,decide_eq_true_iff]
    exact and_congr_right fun ok => choose_iff ok _ _ _ _

end Selection

end Projection

end Yulang.UnifiedInference.StoredReplay
