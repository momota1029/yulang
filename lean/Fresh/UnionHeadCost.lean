import Fresh.UnionHeadEvidence

/-! Count pops, trie nodes examined and trie nodes constructed. The
    graph is indexed once. Proof-only potentials do not run in the VM. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads
open Fresh.Mono (Index)
open Fresh.Mono.Index (height)

def prepare : Components.Graph → Links × Nat
  | [] => (.empty,0)
  | (i,j)::g =>
    let rest := prepare g
    let r := rest.1.readMetered i
    let w := rest.1.writeMetered i (j :: r.1.getD [])
    (w.1,rest.2 + r.2 + w.2)

def sources (g : Components.Graph) := (g.map fun e => height e.1).sum
def destinations (g : Components.Graph) := (g.map fun e => height e.2).sum
def weight (jobs : List Job) := (jobs.map fun p => height p.1).sum

theorem prepare_eq (g) : (prepare g).1 = build g ∧ (prepare g).2 ≤ 2 * sources g := by
  induction g with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e g ih =>
    obtain ⟨i,j⟩ := e
    have r := (prepare g).1.readCost_le i
    unfold Index.readCost at r
    have cost := ih.2
    simp only [prepare,Index.writeMetered_eq,Index.readMetered_fst,build,row]
    constructor
    · rw [ih.1]
    · simp only [sources,List.map_cons,List.sum_cons] at cost ⊢
      omega

theorem scan_bound (g links indexed t xs) :
    let r := scan g links indexed t xs
    r.pops ≤ xs.length + (unspent g t).length ∧
    r.probes ≤ 3 * (weight xs + destinations (unspent g t)) := by
  fun_induction scan with
  | case1 => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | case2 =>
    rename_i t i xs seen k hit ih
    have c := t.readCost_le i
    simp only [weight,List.map_cons,List.sum_cons,Report.charge,seen,List.length_cons] at ih ⊢
    unfold Index.readCost at c
    constructor <;> omega
  | case3 =>
    rename_i t i k xs seen l hit ne
    have c := t.readCost_le i
    simp only [weight,List.map_cons,List.sum_cons,seen,List.length_cons]
    unfold Index.readCost at c
    constructor <;> omega
  | case4 =>
    rename_i t i k xs seen miss r rest w ih
    have h : t.read i = none := by simpa only [seen,Index.readMetered_fst] using miss
    have count := spend_count h g k
    have spent := spend h g k height
    have index : r.1.getD [] = UnionFlow.next g i :=
      (congrArg (fun v => v.getD []) (Index.readMetered_fst links i)).trans (indexed i)
    have eq : weight rest = ((UnionFlow.next g i).map height).sum + weight xs := by
      simp [weight,rest,index,push,List.map_map,Function.comp_def]
    have len : rest.length = (UnionFlow.next g i).length + xs.length := by
      simp only [rest,index,push,List.length_append,List.length_map]
    have c : seen.2 ≤ height i := t.readCost_le i
    have a : r.2 ≤ height i := links.readCost_le i
    have b : w.2 ≤ height i := t.writeCost_le i k
    have result : w.1 = t.write i k := t.writeMetered_fst i k
    have start : weight ((i,k)::xs) = height i + weight xs := by simp [weight]
    simp only [Report.charge,result,len,start,eq,List.length_cons,destinations] at ih ⊢
    constructor <;> omega

def Problem.run (p : Problem) : Report :=
  let index := prepare p.edges
  have ok : ∀ i, row index.1 i = UnionFlow.next p.edges i := by
    intro i
    rw [show index.1 = _ from (prepare_eq p.edges).1,row_eq]
  let r := scan p.edges index.1 ok .empty p.seeds
  {r with probes := r.probes + index.2}

theorem Problem.measured (p : Problem) :
    p.run.marks = p.solve.marks ∧
    p.run.pops ≤ p.seeds.length + p.edges.length ∧
    p.run.probes ≤ 2 * sources p.edges + 3 * (weight p.seeds + destinations p.edges) := by
  obtain ⟨eq,cost⟩ := prepare_eq p.edges
  have h := scan_bound p.edges (build p.edges) (row_eq _) .empty p.seeds
  have h' : unspent p.edges .empty = p.edges := by simp [unspent]
  rw [h'] at h
  have aux (t : Links) (ok : ∀ i, row t i = UnionFlow.next p.edges i)
      (e : t = build p.edges) :
      scan p.edges t ok .empty p.seeds = p.solve := by subst t; rfl
  have link (ok) := aux (prepare p.edges).1 ok eq
  simp only [run,link]
  refine ⟨trivial,h.1,?_⟩
  rw [Nat.add_comm]
  exact Nat.add_le_add cost h.2

end Fresh.Interval.UnionFlow.Returns.Heads
