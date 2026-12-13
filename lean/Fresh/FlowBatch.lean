import Fresh.FlowBits

/-! Split arbitrary inputs into 64-lane words. The transfer counter
    measures actual sweep iterations independently of the representation
    of the condensation. A parameter lookup retains its own bit. -/
namespace Fresh.FlowBatch
open Components (Graph Path)
open Mono (Index)
open FlowBits (Plan Row)
open Interval.UnionFlow (System Scheme Rows)

def chunks (xs : List Nat) : List (List Nat) :=
  if _h : xs = [] then [] else xs.take 64 :: chunks (xs.drop 64)
termination_by xs.length
decreasing_by
  have := List.length_pos_iff.mpr _h
  rw [List.length_drop]
  omega

def passes (n : Nat) := (n+63)/64

theorem partition (xs) :
    (chunks xs).flatten = xs ∧ (chunks xs).length = passes xs.length ∧
    ∀ ys ∈ chunks xs, ys.length ≤ 64 := by
  fun_induction chunks with
  | case1 => simp [*,passes]
  | case2 =>
    rename_i xs ne ih
    have := List.length_pos_iff.mpr ne
    simp only [List.flatten_cons,ih.1,List.take_append_drop,List.length_cons,ih.2.1,
      List.forall_mem_cons,List.length_take,List.length_drop,passes]
    exact ⟨trivial,by omega,Nat.min_le_left ..,ih.2.2⟩

def scan (p : Plan) (r : Row) : Graph → Row × Nat
  | [] => (r,0)
  | (x,y)::es =>
    let (s,n) := scan p (FlowBits.add p r y (FlowBits.read p r x)) es
    (s,n+1)

theorem scanned (p r es) : scan p r es = (FlowBits.sweep p r es,es.length) := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih => simp only [scan,ih,FlowBits.sweep,List.length_cons]

abbrev Table := Index (Nat × Row)

def install (r : Row) (t : Table) : List Nat → Nat → Table
  | [],_ => t
  | i::is,b => (install r t is (b+1)).write i (b,r)

theorem entry (r t xs b i) :
    ((install r t xs b).read i = t.read i ∧ i ∉ xs) ∨
      ∃ k, xs[k]? = some i ∧ (install r t xs b).read i = some (b+k,r) := by
  induction xs generalizing b with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons j xs ih =>
    rw [install,Index.read_write]
    split
    next e => subst j; exact .inr ⟨0,rfl,rfl⟩
    next ne =>
      rcases ih (b+1) with ⟨eq,absent⟩|⟨k,m,hit⟩
      · exact .inl ⟨eq,by simp [absent,ne]⟩
      exact .inr ⟨k+1,m,by rw [hit,Nat.add_right_comm b 1 k,Nat.add_assoc]⟩

def groups (p : Plan) : List (List Nat) → Table × Nat
  | [] => (.empty,0)
  | xs::rest =>
    let (t,n) := groups p rest
    let (r,m) := scan p (FlowBits.seed p xs 0) p.edges
    (install r t xs 0,m+n)

def link (p : Plan) (t : Table) (i j : Nat) :=
  match t.read i with
  | none => false
  | some (k,r) => (FlowBits.read p r j).getLsbD k

variable {p : Plan} {g : Graph}

theorem transfers (p : Plan) (xs) :
    (groups p xs).2 = xs.length * p.edges.length := by
  induction xs with
  | nil => simp [groups]
  | cons x xs ih =>
    simp only [groups,scanned,List.length_cons,Nat.succ_mul,ih]
    exact Nat.add_comm ..

theorem selected (ok : FlowBits.Valid p g) (xs) (short : ∀ ys ∈ xs, ys.length ≤ 64) (i j) :
    link p (groups p xs).1 i j ↔ i ∈ xs.flatten ∧ Path g i j := by
  induction xs with
  | nil => simp [groups,link]
  | cons x xs ih =>
    obtain ⟨le,next⟩ := List.forall_mem_cons.mp short
    rw [groups,scanned,List.flatten_cons,List.mem_append]
    dsimp only
    rcases entry (FlowBits.run p x) (groups p xs).1 x 0 i with ⟨eq,absent⟩ | ⟨k,m,hit⟩
    · unfold FlowBits.run at eq
      simp only [absent,false_or,link,eq]
      exact ih next
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp m
      have mem : i ∈ x := List.mem_iff_getElem?.mpr ⟨k,m⟩
      unfold FlowBits.run at hit
      simp only [link,hit,Nat.zero_add,mem,true_or,true_and]
      exact FlowBits.exact_bit ok (Nat.lt_of_lt_of_le lt le) m j

open Interval.UnionFlow (Scan walk reach pops linear)

/-- Stop launching individual walks once they have traversed more than
    one graph's worth of edges. Only the last walk can overspend. -/
structure Split where
  done : List (Nat × Scan)
  rest : List Nat

def split (g : Graph) : List Nat → Nat → Split
  | [],_ => ⟨[],[]⟩
  | i::is,b =>
    let s := walk g [] [i]
    let t := if s.pops > b+1 then Split.mk [] is else split g is (b+1-s.pops)
    ⟨(i,s)::t.done,t.rest⟩

def individual (g : Graph) (is : List Nat) :=
  is.map fun i => (i,walk g [] [i])

theorem split_ok (g xs b) :
    let s := split g xs b
    s.done ++ individual g s.rest = individual g xs ∧
    s.done.length + s.rest.length = xs.length ∧
    pops s.done ≤ s.done.length + b + g.length := by
  induction xs generalizing b with
  | nil => simp [split,individual,pops]
  | cons i is ih =>
    have one := linear g [i]
    simp only [List.length_cons,List.length_nil] at one
    rw [split]
    dsimp only
    split
    · simp only [individual,List.map_cons,List.cons_append,List.nil_append,pops,List.map_nil,
        List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      exact ⟨trivial,by omega,by omega⟩
    · obtain ⟨all,len,cost⟩ := ih (b+1-(walk g [] [i]).pops)
      refine ⟨congrArg (List.cons _) all,?_,?_⟩
      · simp only [List.length_cons]; omega
      · simp only [pops,List.map_cons,List.sum_cons,List.length_cons] at cost ⊢
        omega

structure Copies where
  test : Nat → Nat → Bool
  cost : Nat
  setup : Nat

def packed (g : Graph) (is : List Nat) : Copies :=
  if is = [] then ⟨fun _ _ => false,0,0⟩ else
    let data := FlowComponents.compute g
    let q := FlowBits.fromState g data.1
    let (t,n) := groups q (chunks is)
    ⟨link q t,n,data.2⟩

def crossing (g : Graph) := (FlowBits.plan g).edges.length

theorem pack_exact (g xs) :
    (∀ i j, (packed g xs).test i j ↔ i ∈ xs ∧ Path g i j) ∧
    (packed g xs).cost = passes xs.length * crossing g := by
  unfold packed
  split
  next e => simp [e,passes]
  obtain ⟨joined,len,short⟩ := partition xs
  dsimp only
  rw [← FlowBits.plan.eq_def]
  rw [transfers (FlowBits.plan g),len]
  exact ⟨fun i j => by rw [selected (FlowBits.planned g) _ short,joined],rfl⟩

def prior (a : List (Nat × Scan)) (i j : Nat) :=
  a.any fun (k,r) => decide (k = i) && decide (j ∈ r.seen)

theorem prior_exact (g xs i j) :
    prior (individual g xs) i j ↔ i ∈ xs ∧ Path g i j := by
  simp only [prior,individual,List.any_map,List.any_eq_true,Function.comp_apply,
    Bool.and_eq_true,decide_eq_true_eq]
  have path : ∀ k, j ∈ (walk g [] [k]).seen ↔ Path g k j := by
    intro k
    change j ∈ reach g [k] ↔ _
    simp [Interval.UnionFlow.path]
  exact ⟨fun ⟨_,m,rfl,h⟩ => ⟨m,(path _).mp h⟩,fun ⟨m,h⟩ => ⟨i,m,rfl,(path _).mpr h⟩⟩

def copies (g : Graph) (xs : List Nat) : Copies :=
  let s := split g xs g.length
  let tail := packed g s.rest
  ⟨fun i j => prior s.done i j || tail.test i j,pops s.done + tail.cost,tail.setup⟩

theorem setup_bound (g xs) : (copies g xs).setup ≤ 7 * g.length := by
  simp only [copies,packed]
  split
  · exact Nat.zero_le _
  exact (FlowComponents.partitioned g).2.2

theorem exact_copy (g xs i j) :
    (copies g xs).test i j = prior (individual g xs) i j := by
  obtain ⟨eq,_,_⟩ := split_ok g xs g.length
  rw [copies,← eq]
  simp only [prior,List.any_append]
  congr 1
  apply Bool.eq_iff_iff.mpr
  exact ((pack_exact ..).1 i j).trans (prior_exact ..).symm

theorem reduced (g xs) :
    (copies g xs).cost ≤ xs.length + 2 * g.length + passes xs.length * crossing g := by
  obtain ⟨_,len,cap⟩ := split_ok g xs g.length
  have le : passes (split g xs g.length).rest.length ≤ passes xs.length := by
    unfold passes; omega
  have n := Nat.mul_le_mul_right (crossing g) le
  simp only [copies,(pack_exact ..).2]
  omega

theorem bounded (g xs) :
    (copies g xs).cost ≤ xs.length + (2 + passes xs.length) * g.length := by
  rw [Nat.add_mul,← Nat.add_assoc]
  exact Nat.le_trans (reduced ..) (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (FlowBits.shorter g)) _)

theorem individual_bound (g : Graph) (xs : List (Nat × Scan))
    (good : ∀ e ∈ xs, e.2 = walk g [] [e.1]) :
    pops xs ≤ xs.length * (1 + g.length) := by
  induction xs with
  | nil => simp [pops]
  | cons i is ih =>
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp good
    have bound := linear g [i.1]
    have rest := ih tail
    simp only [pops,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
      Nat.succ_mul,eq] at bound rest ⊢
    omega

def rounds (n : Nat) := min n (2 + passes n)

theorem no_worse (g xs) :
    (copies g xs).cost ≤ xs.length + rounds xs.length * g.length := by
  have first : (copies g xs).cost ≤ xs.length + xs.length * g.length := by
    obtain ⟨eq,len,_⟩ := split_ok g xs g.length
    have h : pops (split g xs g.length).done ≤
        (split g xs g.length).done.length * (1 + g.length) := by
      apply individual_bound
      intro e m
      have mem := List.mem_append_left (individual g (split g xs g.length).rest) m
      rw [eq] at mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      rfl
    rw [Nat.mul_add,Nat.mul_one] at h
    have pass : passes (split g xs g.length).rest.length ≤ (split g xs g.length).rest.length := by
      unfold passes; omega
    have le : passes (split g xs g.length).rest.length * crossing g ≤
        (split g xs g.length).rest.length * g.length :=
      Nat.mul_le_mul pass (FlowBits.shorter g)
    have sum := congrArg (· * g.length) len
    simp only [Nat.add_mul] at sum
    simp only [copies,(pack_exact ..).2]
    omega
  unfold rounds
  rcases Nat.le_total xs.length (2 + passes xs.length) with h|h
  · rw [Nat.min_eq_left h]; exact first
  · rw [Nat.min_eq_right h]; exact bounded ..

open Interval.UnionFlow (Batch batch)

structure Solved (α : Type) where
  rows : Batch α
  links : Copies

variable {α : Type} [DecidableEq α]

def solve (as : List α) (sys : System α) (xs : List Nat) : Solved α :=
  ⟨batch as sys [],copies sys.edges xs⟩

def scheme (s : Solved α) (i j : Nat) : Interval.UnionFlow.Scheme α :=
  {s.rows.scheme i j with copy := s.links.test i j}

def work (s : Solved α) := s.rows.pops + s.links.cost

theorem projected (as : List α) (sys xs i j) :
    scheme (solve as sys xs) i j = (batch as sys xs).scheme i j := by
  simp only [scheme,solve,exact_copy]
  rfl

theorem checked (as : List α) (sys xs) :
    (solve as sys xs).rows.check sys = (batch as sys xs).check sys := rfl

theorem cost (as : List α) (sys xs) :
    work (solve as sys xs) ≤ as.length *
      (sys.seeds.length + sys.bans.length + 2 * sys.edges.length) +
      (xs.length + rounds xs.length * sys.edges.length) := by
  have h := Interval.UnionFlow.cost as sys []
  rw [List.length_nil,Nat.zero_mul,Nat.add_zero] at h
  exact Nat.add_le_add h (no_worse ..)

/-- Include both DFS passes in addition to worklist pops and edge transfers. -/
def charged (s : Solved α) := work s + s.links.setup

theorem total (as : List α) (sys xs) :
    charged (solve as sys xs) ≤ as.length *
      (sys.seeds.length + sys.bans.length + 2 * sys.edges.length) +
      (xs.length + (rounds xs.length + 7) * sys.edges.length) := by
  rw [Nat.add_mul,← Nat.add_assoc xs.length,← Nat.add_assoc]
  exact Nat.add_le_add (cost as sys xs) (setup_bound sys.edges xs)

theorem total_reduced (as : List α) (sys xs) :
    charged (solve as sys xs) ≤ as.length *
      (sys.seeds.length + sys.bans.length + 2 * sys.edges.length) +
      (xs.length + 9 * sys.edges.length + passes xs.length * crossing sys.edges) := by
  have h := Interval.UnionFlow.cost as sys []
  rw [List.length_nil,Nat.zero_mul,Nat.add_zero] at h
  have le := Nat.add_le_add (Nat.add_le_add h (reduced sys.edges xs))
    (setup_bound sys.edges xs)
  apply Nat.le_trans le
  omega

end Fresh.FlowBatch
