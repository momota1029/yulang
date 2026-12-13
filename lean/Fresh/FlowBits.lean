import Fresh.UnionSchedule
import Fresh.MonoIndex
import Fresh.FlowBuckets

/-! One machine word per center component, one bit per input in a
    batch. Any SCC numbering in descending topological order works.
    The two DFS traversals run just once for the entire batch. -/
namespace Fresh.FlowBits
open Components
open Mono (Index)

structure Plan where
  rep : Nat → Nat
  rank : Nat → Nat
  edges : Graph

def outside (rep : Nat → Nat) (e : Nat × Nat) := rep e.1 != rep e.2

structure Valid (p : Plan) (g : Graph) : Prop where
  same : ∀ i j, p.rep i = p.rep j ↔ Path g i j ∧ Path g j i
  tied : ∀ i j, p.rep i = p.rep j → p.rank i = p.rank j
  falls : ∀ i j, (i,j) ∈ g → p.rep i = p.rep j ∨ p.rank j < p.rank i
  perm : p.edges.Perm (g.filter (outside p.rep))
  sorted : p.edges.Pairwise fun a b => p.rank b.1 ≤ p.rank a.1

def fromState (g : Graph) (s : FlowOrder.State) : Plan :=
  let rank := FlowComponents.number s
  let rep := FlowComponents.key s
  ⟨rep,rank,(FlowBuckets.schedule rank g).filter (outside rep)⟩

def plan (g : Graph) := fromState g (FlowComponents.compute g).1

theorem planned (g) : Valid (plan g) g := by
  obtain ⟨⟨n,r,short⟩,all,_⟩ := FlowComponents.partitioned g
  refine ⟨FlowComponents.equivalent r all, FlowComponents.tied _,
    FlowComponents.falls r all,?_,?_⟩
  · apply List.Perm.filter
    apply FlowBuckets.perm
    intro e mem
    have m := all (List.mem_flatMap.mpr ⟨e,mem,by simp⟩ : e.1 ∈ FlowComponents.nodes g)
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp (r.ready.hit.mpr m)
    simp only [FlowComponents.number,h,Option.getD]
    exact Nat.lt_of_lt_of_le (r.small _ _ h) short
  · exact List.Pairwise.filter _ (FlowBuckets.ordered ..).2

theorem shorter (g) : (plan g).edges.length ≤ g.length :=
  (planned g).perm.length_eq ▸ List.length_filter_le ..

theorem between (g) (i j) :
    (i,j) ∈ (plan g).edges ↔ (i,j) ∈ g ∧ ¬ Path g j i := by
  rw [(planned g).perm.mem_iff,List.mem_filter]
  simp only [outside,bne_iff_ne,ne_eq,(planned g).same]
  exact ⟨fun ⟨e,h⟩ => ⟨e,fun b => h ⟨.next .refl e,b⟩⟩,
    fun ⟨e,h⟩ => ⟨e,fun b => h b.2⟩⟩

theorem cyclic (g) (back : ∀ i j, (i,j) ∈ g → Path g j i) :
    (plan g).edges = [] := by
  cases eq : (plan g).edges with
  | nil => rfl
  | cons e es =>
    obtain ⟨i,j⟩ := e
    have m : (i,j) ∈ (plan g).edges := by rw [eq]; exact .head _
    obtain ⟨edge,no⟩ := (between ..).mp m
    exact False.elim (no (back i j edge))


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
  have sub : p.edges ⊆ g := fun _ m => (List.mem_filter.mp (ok.perm.subset m)).1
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
    | @next a b _ e ih =>
      by_cases eq : p.rep a = p.rep b
      · simpa only [has,read,eq] using ih
      exact closed ok _ sub ok.sorted _ _ _ _ (ok.perm.mem_iff.mpr
        (List.mem_filter.mpr ⟨e,by simp [outside,eq]⟩)) ih

end Fresh.FlowBits
