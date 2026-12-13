import Fresh.UnionSchedule
import Fresh.MonoIndex

/-! One machine word per center component, one bit per input in a
    batch. Any SCC numbering in descending topological order works.
    The reference constructor uses the existing declaration scheduler. -/
namespace Fresh.FlowBits
open Components
open Interval.Scc (Program)
open Mono (Index)

structure Plan where
  rep : Nat → Nat
  rank : Nat → Nat
  edges : Graph

structure Valid (p : Plan) (g : Graph) : Prop where
  same : ∀ i j, p.rep i = p.rep j ↔ Path g i j ∧ Path g j i
  tied : ∀ i j, p.rep i = p.rep j → p.rank i = p.rank j
  falls : ∀ i j, (i,j) ∈ g → p.rep i = p.rep j ∨ p.rank j < p.rank i
  perm : p.edges.Perm g
  sorted : p.edges.Pairwise fun a b => p.rank b.1 ≤ p.rank a.1

def graph (g : Graph) : Program where
  names := g.flatMap fun e => [e.1,e.2]
  calls := g.map fun (i,j) => ⟨i,j,.any,.any⟩
  variance := fun _ => .invariant
  captured := []
  arg := fun _ => .any
  bounds := fun _ => []

theorem graph_eq (g) : (graph g).graph = g := by
  simp only [graph,Interval.Scc.Program.graph,List.map_map]
  exact List.map_id g

def root (q : Program) (i : Nat) := (q.members i).head?.getD i

def roots (q : Program) : List Nat → Index Nat
  | [] => .empty
  | x::xs => (roots q xs).write x (root q x)

theorem indexed (q xs i) : (roots q xs).read i = if i ∈ xs then some (root q i) else none := by
  induction xs with
  | nil => simp [roots]
  | cons j js ih =>
    by_cases eq : i = j <;> simp [roots,eq,ih]

def cached (q : Program) : Nat → Nat :=
  let t := roots q q.names.eraseDups
  fun i => (t.read i).getD i

theorem cached_eq (g) : cached (graph g) = root (graph g) := by
  funext i
  simp only [cached,indexed,List.mem_eraseDups]
  split
  · rfl
  next absent =>
    unfold root
    cases h : (graph g).members i with
    | nil => rfl
    | cons a l =>
      have e : a ∈ (graph g).members i := by rw [h]; exact .head _
      have back := ((graph g).members_exact i a).mp e |>.2.2
      rw [graph_eq] at back
      cases back with
      | refl => rfl
      | next _ edge => exact False.elim (absent (List.mem_flatMap.mpr ⟨_,edge,by simp⟩))

def plan (g : Graph) : Plan :=
  let q := graph g
  ⟨cached q,q.rank,g.mergeSort fun a b => decide (q.rank b.1 ≤ q.rank a.1)⟩

theorem together (q : Program) (i) :
    Path q.graph i (root q i) ∧ Path q.graph (root q i) i := by
  unfold root
  cases h : (q.members i).head? with
  | none => exact ⟨.refl,.refl⟩
  | some j =>
    obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp h
    exact ((q.members_exact i j).mp (by rw [eq]; exact .head _)).2

theorem member {g i j} (h : Path g i j) : i = j ∨ j ∈ (graph g).names := by
  cases h with
  | refl => exact .inl rfl
  | next _ e => exact .inr (List.mem_flatMap.mpr ⟨_,e,by simp⟩)

theorem related {g i j} (a : Path g i j) (b : Path g j i) :
    root (graph g) i = root (graph g) j ∧ (graph g).rank i = (graph g).rank j := by
  rcases member a with rfl|m
  · exact ⟨rfl,rfl⟩
  have h := ((graph g).members_exact i j).mpr
    ⟨m,by rw [graph_eq]; exact a,by rw [graph_eq]; exact b⟩
  refine ⟨?_,(Interval.Scc.Program.same_rank h).symm⟩
  rw [root,root,Interval.Scc.Program.same_members h]
  cases e : (graph g).members i with
  | nil => rw [e] at h; contradiction
  | cons => rfl

theorem planned (g) : Valid (plan g) g := by
  have same (i j) : root (graph g) i = root (graph g) j ↔ Path g i j ∧ Path g j i := by
    constructor
    · intro eq
      have a := together (graph g) i
      have b := together (graph g) j
      rw [graph_eq,eq] at a
      rw [graph_eq] at b
      exact ⟨a.1.trans b.2,b.1.trans a.2⟩
    · exact fun ⟨a,b⟩ => (related a b).1
  unfold plan
  dsimp only
  rw [cached_eq]
  refine ⟨same,fun i j h => (related ((same i j).mp h).1 ((same i j).mp h).2).2,
    ?_,List.mergeSort_perm ..,?_⟩
  · intro i j edge
    have fwd : Path g i j := .next .refl edge
    by_cases eq : root (graph g) i = root (graph g) j
    · exact .inl eq
    have decl : i ∈ (graph g).names := List.mem_flatMap.mpr ⟨_,edge,by simp⟩
    exact .inr (Interval.Scc.Program.shorter decl
      (by rw [graph_eq]; exact fwd)
      (by rw [graph_eq]; exact fun h => eq ((same i j).mpr ⟨fwd,h⟩)))
  · have ord := List.pairwise_mergeSort
      (le := fun (a b : Nat × Nat) => decide ((graph g).rank b.1 ≤ (graph g).rank a.1))
      (by simp; exact fun _ _ _ h t => Nat.le_trans t h)
      (by simp; exact fun _ _ => Nat.le_total ..) g
    simpa only [decide_eq_true_eq] using ord

abbrev Row := Index (BitVec 64)

variable (p : Plan)

def read (r : Row) (i : Nat) := (r.read (p.rep i)).getD 0
def has (r : Row) (i k : Nat) := (read p r i).getLsbD k = true

def add (r : Row) (i : Nat) (x : BitVec 64) :=
  r.write (p.rep i) (read p r i ||| x)

theorem added (r i x j k) :
    has p (add p r i x) j k ↔ has p r j k ∨ p.rep j = p.rep i ∧ x.getLsbD k := by
  by_cases eq : p.rep j = p.rep i
  · simp [has,read,add,eq,BitVec.getLsbD_or]
  · simp [has,read,add,eq]

def seed : List Nat → Nat → Row
  | [],_ => .empty
  | i::is,b => add p (seed is (b+1)) i ((1 : BitVec 64) <<< b)

theorem seeded (is : List Nat) (b i k : Nat) (lt : k < 64) :
    has p (seed p is b) i k ↔ ∃ j x, is[j]? = some x ∧ k = b+j ∧ p.rep i = p.rep x := by
  induction is generalizing b with
  | nil => simp [seed,has,read]
  | cons a is ih =>
    rw [seed,added,ih]
    have bit : ((1 : BitVec 64) <<< b).getLsbD k = true ↔ k = b := by
      simp [lt]
      constructor
      · rintro ⟨ge,le⟩
        exact Nat.le_antisymm (Nat.le_of_sub_eq_zero le) ge
      rintro rfl
      simp
    rw [bit]
    constructor
    · rintro (⟨j,x,m,eq,r⟩|⟨r,e⟩)
      · exact ⟨j+1,x,m,by omega,r⟩
      exact ⟨0,a,rfl,e,r⟩
    · rintro ⟨j,x,m,e,r⟩
      cases j with
      | zero => cases m; exact .inr ⟨r,e⟩
      | succ j => exact .inl ⟨j,x,m,by omega,r⟩

def sweep (r : Row) : Graph → Row
  | [] => r
  | (a,b)::es => sweep (add p r b (read p r a)) es

theorem keep (es r i k) : has p r i k → has p (sweep p r es) i k := by
  induction es generalizing r with
  | nil => exact id
  | cons e es ih => exact fun h => ih _ ((added ..).mpr (.inl h))

variable {p} {g : Graph}

theorem sound (ok : Valid p g) (es : Graph) (sub : es ⊆ g) (x k r)
    (initial : ∀ i, has p r i k → Path g x i) :
    ∀ i, has p (sweep p r es) i k → Path g x i := by
  induction es generalizing r with
  | nil => exact initial
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    apply ih (fun _ m => sub (.tail _ m))
    intro i h
    rcases (added ..).mp h with prior|⟨same,m⟩
    · exact initial i prior
    exact ((initial a m).next (sub (.head _))).trans ((ok.same i b).mp same).2

/-- No later edge can introduce a new bit at a source already passed. -/
theorem frozen (ok : Valid p g) (es : Graph) (sub : es ⊆ g) (r i k)
    (later : ∀ e ∈ es, p.rank e.1 ≤ p.rank i) :
    has p (sweep p r es) i k → has p r i k := by
  induction es generalizing r with
  | nil => exact id
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨lo,tail⟩ := List.forall_mem_cons.mp later
    intro hit
    have m := ih (fun _ h => sub (.tail _ h)) _ tail hit
    rcases (added ..).mp m with h | ⟨eq,v⟩
    · exact h
    rcases ok.falls a b (sub (.head _)) with same | less
    · unfold has
      unfold read at v ⊢
      rw [eq,← same]
      exact v
    have := ok.tied _ _ eq
    change p.rank a ≤ p.rank i at lo
    exact False.elim (Nat.not_lt_of_le lo (this ▸ less : p.rank i < p.rank a))

theorem closed (ok : Valid p g) (es : Graph) (sub : es ⊆ g)
    (order : es.Pairwise fun a b => p.rank b.1 ≤ p.rank a.1) (r k) :
    ∀ a b, (a,b) ∈ es → has p (sweep p r es) a k → has p (sweep p r es) b k := by
  induction es generalizing r with
  | nil => simp
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp order
    have tail : es ⊆ g := fun _ m => sub (.tail _ m)
    intro a b m h
    cases m with
    | tail _ m => exact ih tail rest _ _ _ m h
    | head =>
      rw [sweep]
      apply keep
      have prior := frozen ok es tail _ _ _ later h
      rcases (added ..).mp prior with before|⟨_,v⟩
      · exact (added ..).mpr (.inr ⟨rfl,before⟩)
      exact (added ..).mpr (.inr ⟨rfl,v⟩)

def run (p : Plan) (is : List Nat) := sweep p (seed p is 0) p.edges

theorem exact_bit (ok : Valid p g) {is : List Nat} {k x} (lt : k < 64) (src : is[k]? = some x) (j) :
    has p (run p is) j k ↔ Path g x j := by
  have sub : p.edges ⊆ g := fun _ => ok.perm.mem_iff.mp
  constructor
  · apply sound ok _ sub
    intro i h
    obtain ⟨l,y,e,q,same⟩ := (seeded p is 0 _ k lt).mp h
    rw [Nat.zero_add] at q
    subst l
    cases Option.some.inj (src.symm.trans e)
    exact ((ok.same ..).mp same).2
  · intro path
    induction path with
    | refl => exact keep p p.edges _ x k ((seeded p is 0 _ k lt).mpr ⟨k,x,src,(Nat.zero_add k).symm,rfl⟩)
    | next _ e ih => exact closed ok _ sub ok.sorted _ _ _ _ (ok.perm.mem_iff.mpr e) ih

end Fresh.FlowBits
