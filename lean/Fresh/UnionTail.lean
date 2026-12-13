import Fresh.UnionPacked

/-! A producer returns a computation to its caller. A jump forwards
    that computation without installing another handler. A scalar call
    instead asks for the result under the callee's handler context.
    A context uses a single set of choices for every reachable exit. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Body Step)
variable {n : Nat}

inductive Tree (n : Nat) where
  | leaf (slot : Nat) (code : Term n)
  | jump (slot target : Nat) (arg : Expr)
  | split (slot : Nat) (cond : Expr) (yes no : Tree n)

def Tree.edges : Tree n → List Nat
  | .leaf .. => []
  | .jump _ f _ => [f]
  | .split _ _ l r => l.edges ++ r.edges

def Tree.leaves : Tree n → List (Term n)
  | .leaf _ t => [t]
  | .jump .. => []
  | .split _ _ l r => l.leaves ++ r.leaves

inductive Part (n : Nat) where
  | scalar (expr : Expr)
  | producer (root : Nat) (tree : Tree n)

def Part.root : Part n → Option Nat
  | .scalar _ => none
  | .producer i _ => some i

def Part.edges : Part n → List Nat
  | .scalar _ => []
  | .producer _ t => t.edges

def Part.leaves : Part n → List (Term n)
  | .scalar _ => []
  | .producer _ t => t.leaves

structure UnitDef (n : Nat) where
  param : Nat
  part : Part n

structure Package (n : Nat) where
  names : List Nat
  decl : Nat → UnitDef n
  steps : Nat → List (Step n)
  fuel : Nat

namespace Package
variable (p : Package n)

def roots := (p.names.filterMap fun i => (p.decl i).part.root).eraseDups

def graph : Components.Graph :=
  p.names.eraseDups.flatMap fun i => (p.decl i).part.edges.map (i,·)

theorem graph_iff (i j) :
    (i,j) ∈ p.graph ↔ i ∈ p.names ∧ j ∈ (p.decl i).part.edges := by
  simp [graph]

/-- The seed is a caller's receiver, before selecting any method. -/
def scan (r : Nat) := walk p.graph [] [r]

theorem visited (r i) : i ∈ (p.scan r).seen ↔ Components.Path p.graph r i := by
  change i ∈ reach p.graph [r] ↔ _
  simp only [path,List.mem_singleton,exists_eq_left]

theorem pops (r) : (p.scan r).pops ≤ 1 + p.graph.length :=
  linear _ [r]

theorem total_pops : (p.roots.map fun r => (p.scan r).pops).sum ≤
    p.roots.length * (1 + p.graph.length) := by
  generalize p.roots = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := p.pops r
    omega

def exits (r : Nat) :=
  (p.scan r).seen.flatMap fun i => (p.decl i).part.leaves

theorem exit_iff (r t) : t ∈ p.exits r ↔
    ∃ i, Components.Path p.graph r i ∧ t ∈ (p.decl i).part.leaves := by
  simp only [exits,List.mem_flatMap,visited]

def Coherent := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).part.edges,
  (p.decl j).part.root = (p.decl i).part.root

def coherent := p.names.all fun i => (p.decl i).part.edges.all fun j =>
  decide ((p.decl j).part.root = (p.decl i).part.root)

theorem coherent_iff : p.coherent = true ↔ p.Coherent := by
  simp [coherent,Coherent]

theorem same_root (ok : p.Coherent) {r i} (h : Components.Path p.graph r i) :
    (p.decl i).part.root = (p.decl r).part.root := by
  induction h with
  | refl => rfl
  | next _ e ih =>
    obtain ⟨m,a⟩ := (p.graph_iff ..).mp e
    exact (ok _ m _ a).trans ih

private theorem walk_eq {g h : Components.Graph} {P : Nat → Prop}
    (step : ∀ i, P i → next g i = next h i)
    (closed : ∀ i j, (i,j) ∈ g → P i → P j)
    (seen todo : List Nat) (start : ∀ i ∈ todo, P i) :
    walk g seen todo = walk h seen todo := by
  fun_induction walk g seen todo with
  | case1 => rw [walk]
  | case2 =>
    rename_i i more mem ih
    rw [walk,ih (fun j m => start _ (.tail _ m))]
    simp only [mem,↓reduceDIte]
  | case3 =>
    rename_i i more fresh ih
    have pi := start i (.head _)
    rw [walk]
    simp only [fresh,↓reduceDIte,← step i pi]
    rw [ih]
    exact List.forall_mem_append.mpr ⟨fun j m => closed _ _ ((mem_next ..).mp m) pi,
      fun j m => start _ (.tail _ m)⟩

private theorem outgoing (d : Nat → List Nat) (i : Nat) {ns : List Nat} (unique : ns.Nodup) :
    next (ns.flatMap fun j => (d j).map (j,·)) i = if i ∈ ns then d i else [] := by
  induction ns with
  | nil => simp [next]
  | cons j js ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp unique
    specialize ih nd
    unfold next at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.map_append,ih,List.filter_map]
    by_cases eq : j = i
    · subst j
      simp [Function.comp_def,ne]
    · have empty (xs : List Nat) :
          xs.filter ((fun (e : Nat × Nat) => decide (e.1 = i)) ∘ Prod.mk j) = [] := by
        induction xs with
        | nil => rfl
        | cons _ _ tail => rw [List.filter_cons,ite_eq_right (by simp [eq])]; exact tail
      rw [empty]
      simp [Ne.symm eq]

/-- Reordering declarations leaves each definition's own list of
    outgoing calls intact, hence even the order of the visited exits. -/
theorem scan_eq (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns) (r : Nat) :
    p.scan r = ({p with names := ns} : Package n).scan r := by
  have eq (i) : next p.graph i = next ({p with names := ns} : Package n).graph i := by
    have h (xs : List Nat) : xs.eraseDups.Nodup := (Scc.Program.distinct (fun _ => 1) xs).1
    unfold graph
    rw [outgoing _ _ (h p.names),outgoing _ _ (h ns)]
    simp only [List.mem_eraseDups,same]
  exact walk_eq (P := fun _ => True) (fun i _ => eq i) (by simp) _ _ (by simp)

/-- Charge each pop after the seed to an edge owned by this context. -/
private def block (p : Package n) (g : Components.Graph) (r : Nat) :=
  g.filter fun e => decide ((p.decl e.1).part.root = some r)

private theorem block_pops (ok : p.Coherent) {r} (root : (p.decl r).part.root = some r) :
    (p.scan r).pops ≤ 1 + (p.block p.graph r).length := by
  let P := fun i => (p.decl i).part.root = some r
  have step (i) (hi : P i) : next p.graph i = next (p.block p.graph r) i := by
    rw [next,next,block,List.filter_filter]
    congr 1
    apply List.filter_congr
    rintro ⟨j,k⟩ _
    by_cases eq : j = i
    · subst j; simp [show (p.decl i).part.root = some r from hi]
    · simp [eq]
  have closed (i j) (e : (i,j) ∈ p.graph) (hi : P i) : P j := by
    obtain ⟨m,h⟩ := (p.graph_iff ..).mp e
    exact (ok i m j h).trans hi
  rw [scan,walk_eq step closed [] [r] (by simpa using root)]
  exact linear _ [r]

private theorem split_len (g : Components.Graph) (r : Nat) :
    (p.block g r).length +
      (g.filter fun e => !decide ((p.decl e.1).part.root = some r)).length = g.length := by
  unfold block
  induction g with
  | nil => rfl
  | cons e es ih =>
    by_cases eq : (p.decl e.1).part.root = some r <;> simp [eq] at ih ⊢ <;> omega

private theorem blocks_bound (rs : List Nat) (unique : rs.Nodup) (g : Components.Graph) :
    (rs.map fun r => (p.block g r).length).sum ≤ g.length := by
  induction rs generalizing g with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    let rest := g.filter fun e => !decide ((p.decl e.1).part.root = some r)
    have same : (rs.map fun i => (p.block g i).length) = rs.map fun i => (p.block rest i).length := by
      apply List.map_congr_left
      intro i m
      have ne : i ≠ r := fun h => fresh (h ▸ m)
      unfold block rest
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro e _
      by_cases hit : (p.decl e.1).part.root = some i <;> simp [hit,ne]
    rw [List.map_cons,List.sum_cons,same]
    exact Nat.le_trans (Nat.add_le_add_left (ih nd rest) _) (Nat.le_of_eq (p.split_len g r))

theorem linear_pops (ok : p.Coherent) (valid : ∀ r ∈ p.roots, (p.decl r).part.root = some r) :
    (p.roots.map fun r => (p.scan r).pops).sum ≤ p.roots.length + p.graph.length := by
  have unique : p.roots.Nodup := (Scc.Program.distinct (fun _ => 1) _).1
  refine Nat.le_trans ?_ (Nat.add_le_add_left (p.blocks_bound _ unique p.graph) _)
  generalize p.roots = rs at valid ⊢
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨yes,tail⟩ := List.forall_mem_cons.mp valid
    specialize ih tail
    have := p.block_pops ok yes
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end Package

end Fresh.Interval.UnionFlow.Tail
