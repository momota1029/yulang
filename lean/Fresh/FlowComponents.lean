import Fresh.FlowOrder

/-! Kosaraju's second pass visits the original graph once in the
    reverse finishing order of its transpose. Component numbers increase
    from sinks to sources. Already marked roots are harmless. -/
namespace Fresh.FlowComponents
open FlowOrder
open Components (Graph Path)
open Interval.UnionFlow (reverse reversed)

structure Layers (g : Graph) (s : State) (n : Nat) : Prop where
  ready : Ready g [] s
  small : ∀ i k, s.seen.read i = some k → k < n
  tied : ∀ i j k, s.seen.read i = some k → s.seen.read j = some k → Mutual g i j
  desc : ∀ i j k l, s.seen.read i = some k → s.seen.read j = some l → Path g i j → l ≤ k

theorem start (g) : Layers g {} 0 := ⟨empty _,by simp,by simp,by simp⟩

variable {g : Graph} {s t : State} {n i j k : Nat} {pre rest : List Nat}

theorem sink (top : Ready (reverse g) [] t) (pos : t.order = pre ++ i::rest)
    (done : Ready g [] s) (before : pre ⊆ s.order) (all : j ∈ t.order)
    (reach : Path g i j) (fresh : j ∉ s.order) : Path g j i := by
  rw [pos] at all
  rcases List.mem_append.mp all with m|m
  · exact False.elim (fresh (before m))
  rcases List.mem_cons.mp m with rfl|m
  · exact .refl
  have distinct := top.distinct
  rw [pos] at distinct
  have ne := (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
  obtain ⟨x,mem,out,back⟩ := top.cuts (pre ++ [i]) rest
    (by rw [pos,List.append_assoc]; rfl) j m i ne ((reversed g j i).mpr reach)
  have path := (reversed g j x).mp out
  simp only [List.append_nil,List.mem_append,List.mem_singleton] at mem
  rcases mem with m|rfl
  · exact False.elim (fresh (done.forward (before m) path))
  exact (reversed ..).mp back

def visitRoot (g : Graph) (n i : Nat) (s : State) :=
  visit (adjacency g) n (1+g.length) [i] s

theorem root (ok : Layers g s n) (i) :
    Finished g [] [i] s (visitRoot g n i s) ∧ Painted g n [i] s (visitRoot g n i s) := by
  rw [visitRoot,adjacency_eq]
  exact ⟨finished _ _ _ _ _ _ ok.ready (by simp)
    (Nat.add_le_add_left (potential_le ..) _),painted _ _ _ _ _⟩

theorem extend (top : Ready (reverse g) [] t)
    (targets : ∀ a b, (a,b) ∈ g → b ∈ t.order)
    (pos : t.order = pre ++ i::rest)
    (ok : Layers g s n) (before : pre ⊆ s.order) :
    Layers g (visitRoot g n i s) (n+1) := by
  obtain ⟨finished,paint⟩ := root ok i
  have row (x k) (hit : (visitRoot g n i s).seen.read x = some k) :
      (s.seen.read x = some k ∧ k < n) ∨ (k = n ∧ x ∉ s.order ∧ Mutual g i x) := by
    rcases paint x with eq|⟨miss,mark,y,mem,reach⟩
    · rw [eq] at hit
      exact .inl ⟨hit,ok.small _ _ hit⟩
    cases List.mem_singleton.mp mem
    have no : x ∉ s.order := fun m => by
      have seen := ok.ready.hit.mpr m
      rw [miss] at seen; contradiction
    have named : x ∈ t.order := by
      cases reach with
      | refl => rw [pos]; simp
      | next _ e => exact targets _ _ e
    exact .inr ⟨Option.some.inj (hit.symm.trans mark),no,reach,
      sink top pos ok.ready before named reach no⟩
  refine ⟨finished.ready,?_,?_,?_⟩
  · intro x k hit
    rcases row x k hit with h|h <;> omega
  · intro x y k h l
    rcases row x k h with a|a <;> rcases row y k l with b|b
    · exact ok.tied _ _ _ a.1 b.1
    · exact False.elim ((Nat.ne_of_lt a.2) b.1)
    · exact False.elim ((Nat.ne_of_lt b.2) a.1)
    exact ⟨a.2.2.2.trans b.2.2.1,b.2.2.2.trans a.2.2.1⟩
  · intro x y k l h r path
    rcases row x k h with a|a <;> rcases row y l r with b|b
    · exact ok.desc _ _ _ _ a.1 b.1 path
    · exact False.elim (b.2.1 (ok.ready.forward (ok.ready.hit.mp (by rw [a.1];rfl)) path))
    · omega
    omega

def pass (adj : Nat → List Nat) (fuel : Nat) : List Nat → State → Nat → State
  | [],s,_ => s
  | i::is,s,n => pass adj fuel is (visit adj n fuel [i] s) (n+1)

theorem ordered_pass (top : Ready (reverse g) [] t)
    (targets : ∀ a b, (a,b) ∈ g → b ∈ t.order) (pos : t.order = pre ++ rest)
    (ok : Layers g s n) (before : pre ⊆ s.order) :
    let out := pass (adjacency g) (1+g.length) rest s n
    Layers g out (n+rest.length) ∧ t.order ⊆ out.order ∧
    out.pops + potential g [] out ≤ s.pops + rest.length + potential g [] s := by
  induction rest generalizing pre s n with
  | nil =>
    simp only [List.append_nil] at pos
    exact ⟨ok,pos ▸ before,Nat.le_refl _⟩
  | cons i rest ih =>
    have step := extend top targets pos ok before
    have fin := (root ok i).1
    have covered : pre ++ [i] ⊆ (visitRoot g n i s).order := by
      intro j m
      rcases List.mem_append.mp m with e|e
      · exact fin.keeps (before e)
      exact (fin.covers j e).resolve_right List.not_mem_nil
    have next := ih (pre := pre ++ [i]) (by rw [pos,List.append_assoc];rfl) step covered
    simp only [pass,List.length_cons]
    rw [show n+(rest.length+1) = n+1+rest.length by omega]
    refine ⟨next.1,next.2.1,Nat.le_trans next.2.2 ?_⟩
    have spent := fin.bound
    simp only [List.length_cons,List.length_nil] at spent
    omega

def nodes (g : Graph) := g.flatMap fun e => [e.1,e.2]

theorem node_count (g) : (nodes g).length = 2*g.length := by
  induction g with
  | nil => rfl
  | cons e es ih =>
    simp only [nodes,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

def compute (g : Graph) : State × Nat :=
  let top := first (reverse g) (nodes g)
  let out := pass (adjacency g) (1+g.length) top.order {} 0
  (out,top.pops + out.pops)

theorem partitioned (g) :
    (∃ n, Layers g (compute g).1 n ∧ n ≤ 3 * g.length) ∧ nodes g ⊆ (compute g).1.order ∧
      (compute g).2 ≤ 7*g.length := by
  let top := first (reverse g) (nodes g)
  obtain ⟨ready,all,short,cost⟩ := ordered (reverse g) (nodes g)
  have ends : ∀ a b, (a,b) ∈ g → b ∈ top.order :=
    fun a b e => all (List.mem_flatMap.mpr ⟨(a,b),e,by simp⟩)
  obtain ⟨final,hit,bound⟩ := ordered_pass ready ends (pre := []) (rest := top.order)
    rfl (start g) (List.nil_subset _)
  have h := potential_le g [] {}
  rw [node_count,show (reverse g).length = g.length by simp [reverse]] at cost
  refine ⟨⟨_,final,?_⟩,List.Subset.trans all hit,?_⟩
  · simp only [top]; omega
  simp only [top,compute] at bound ⊢
  omega

def number (s : State) (i : Nat) := (s.seen.read i).getD 0

/-- Unmentioned isolated vertices have their own keys, disjoint from
    the dense labels of all vertices that occur on an edge. -/
def key (s : State) (i : Nat) : Nat :=
  match s.seen.read i with
  | none => 2*i+1
  | some n => 2*n

theorem named (all : nodes g ⊆ s.order) (h : Path g i j) :
    i = j ∨ j ∈ s.order := by
  cases h with
  | refl => exact .inl rfl
  | next _ e => exact .inr (all (List.mem_flatMap.mpr ⟨_,e,by simp⟩))

theorem equivalent (ok : Layers g s n) (all : nodes g ⊆ s.order) (i j) :
    key s i = key s j ↔ Path g i j ∧ Path g j i := by
  constructor
  · unfold key
    cases ei : s.seen.read i <;> cases ej : s.seen.read j <;> dsimp only <;> intro h
    · have : i = j := by omega
      subst j; exact ⟨.refl,.refl⟩
    · exfalso; omega
    · exfalso; omega
    rename_i x y
    have : x = y := by omega
    subst y; exact ok.tied _ _ _ ei ej
  · rintro ⟨a,b⟩
    rcases named all a with rfl | m
    · rfl
    obtain ⟨k,u⟩ := Option.isSome_iff_exists.mp (ok.ready.hit.mpr m)
    obtain ⟨l,v⟩ := Option.isSome_iff_exists.mp (ok.ready.hit.mpr (ok.ready.forward m b))
    have eq := Nat.le_antisymm (ok.desc _ _ _ _ u v b) (ok.desc _ _ _ _ v u a)
    simp only [key,u,v,eq]

theorem tied (s i j) (h : key s i = key s j) : number s i = number s j := by
  unfold key at h
  unfold number
  cases ei : s.seen.read i <;> cases ej : s.seen.read j <;> simp only [ei,ej,Option.getD] at h ⊢ <;> omega

theorem falls (ok : Layers g s n) (all : nodes g ⊆ s.order) (i j) (e : (i,j) ∈ g) :
    key s i = key s j ∨ number s j < number s i := by
  obtain ⟨k,u⟩ := Option.isSome_iff_exists.mp (ok.ready.hit.mpr
    (all (List.mem_flatMap.mpr ⟨(i,j),e,by simp⟩ : i ∈ nodes g)))
  obtain ⟨l,v⟩ := Option.isSome_iff_exists.mp (ok.ready.hit.mpr
    (all (List.mem_flatMap.mpr ⟨(i,j),e,by simp⟩ : j ∈ nodes g)))
  have le := ok.desc i j k l u v (.next .refl e)
  simp only [number,key,u,v,Option.getD]
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .inl rfl
  · exact .inr lt

end Fresh.FlowComponents
