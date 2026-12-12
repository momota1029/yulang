import Fresh.BlockPass

/-!
Shrink every occurrence of a shared signature with the same anchor list.
Each body can then transport its local binders independently. The bound
depends on the block, the fixed environment and the requested types only.
-/
namespace Fresh.RecBlock.Problem
open Small Refine

def ambient (b : Problem) := Capture.concrete b.outer b.env
def fixedNodes (b : Problem) :=
  b.ambient.flatMap anchors ++ b.requests.flatMap (fun q => pins q.2)

def budget (b : Problem) := (b.members.map (fun m => cost m.body)).sum
def level (b : Problem) := envHeight b.ambient + 1
def depth (b : Problem) := b.level + 2 * b.budget + 1
def capacity (b : Problem) := 1 + b.fixedNodes.length + b.slots * 2 ^ b.depth

private def compact (A : List Input) (σ : Assumptions) : Assumptions :=
  fun i => ⟨shrink A (σ i).arg, shrink A (σ i).out⟩

private theorem local_size {Δ ms ρ σ ws} (ok : (compile Δ ms).check ρ ⟨σ,ws⟩ = true) :
    ws.flatten.length = localCount ms := by
  induction ms generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons => contradiction
  | cons m ms ih =>
    cases ws with
    | nil => contradiction
    | cons xs ws =>
      obtain ⟨⟨t,h,_⟩,tail⟩ := (check_cons _ _ _ _ _ _ _).mp ok
      have len : xs.length = m.body.slots := by
        by_cases e : xs.length = m.body.slots
        · exact e
        · simp [Fresh.Scheme.instantiate,synth,e] at h
      rw [List.flatten_cons, List.length_append, len, ih tail]
      rfl

private theorem push {A L h k s t Γ Δ} (r : Rel A L h k s t)
    (env : EnvRel A L h k Γ Δ) : EnvRel A L h k (s :: Γ) (t :: Δ) := by
  intro i x hx
  cases i with
  | zero => simp at hx; subst x; exact ⟨_,rfl,r⟩
  | succ i => exact env i x hx

variable {b : Problem} {A : List Input} {L : List String} {σ τ : Assumptions}

private structure Context (b : Problem) (A : List Input) (L : List String)
    (σ τ : Assumptions) : Prop where
  ground : EnvRel A L b.level b.depth b.ambient b.ambient
  agree : ∀ i ∈ b.ids, τ i = compact A σ i
  arg : ∀ i ∈ b.ids, Seen A L b.depth (σ i).arg
  out : ∀ i ∈ b.ids, Seen A L b.depth (σ i).out

private theorem Context.env (c : Context b A L σ τ) (m : Member) (mem : m ∈ b.members) :
    EnvRel A L b.level b.depth
      ((σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ b.ambient))
      ((τ m.id).arg.ty :: (m.peers.map (fun j => (τ j).ty) ++ b.ambient)) := by
  have contain : m.id :: m.peers ⊆ b.ids := by
    intro i hi
    rw [ids,List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨m,mem,hi⟩)
  obtain ⟨own,peers⟩ := List.cons_subset.mp contain
  apply push
  · rw [c.agree _ own]
    exact .opaqueTy (c.arg _ own)
  generalize m.peers = js at peers ⊢
  induction js with
  | nil => exact c.ground
  | cons j js ih =>
    obtain ⟨hj,hjs⟩ := List.cons_subset.mp peers
    simp only [List.map_cons, List.cons_append]
    apply push _ (ih hjs)
    rw [c.agree _ hj]
    exact .arr (c.arg _ hj) (.opaqueTy (c.out _ hj))

private theorem cost_le (m : Member) (h : m ∈ b.members) : cost m.body ≤ b.budget := by
  unfold budget
  generalize b.members = ms at h ⊢
  induction ms with
  | nil => contradiction
  | cons a ms ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Collect the transported lambda witnesses in the order consumed by
    testBodies. The result constraint is transported along with the body. -/
private theorem transfer {Q : List Input} (c : Context b A L σ τ)
    (labs : ∀ m ∈ b.members, names m.body ⊆ L)
    (range : ∀ x, shrink A x ∈ Q)
    {ms ws} (part : ms ⊆ b.members)
    (seen : ∀ x ∈ List.flatten ws, Seen A L b.depth x)
    (ok : (compile b.env ms).check b.outer ⟨σ,ws⟩ = true) :
    ∃ ys : List Input, ys ⊆ Q ∧ ys.length = localCount ms ∧
      (compile b.env ms).check b.outer ⟨τ,chunks ms ys⟩ = true := by
  induction ms generalizing ws with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨hm,tail⟩ := List.cons_subset.mp part
    cases ws with
    | nil => contradiction
    | cons xs ws =>
      obtain ⟨⟨t,h,sub⟩,rest⟩ := (check_cons _ _ _ _ _ _ _).mp ok
      have len : xs.length = m.body.slots := by
        by_cases e : xs.length = m.body.slots
        · exact e
        · simp [Fresh.Scheme.instantiate,synth,e] at h
      rw [instantiate_eq _ _ _ len] at h
      simp only [List.flatten_cons, List.forall_mem_append] at seen
      have enough : b.level + 2 * cost m.body + 1 ≤ b.depth := by
        have := cost_le _ hm
        unfold depth
        omega
      obtain ⟨y,hy,u,hu,r⟩ := transport seen.1 (fun x _ => range x) (c.env m hm)
        (labs m hm) enough (decorated_mem xs m.body 0 (by simp [len])) h
      obtain ⟨zs,hz,lz,eq⟩ := realizable hy
      obtain ⟨ys,sy,ly,good⟩ := ih tail seen.2 rest
      refine ⟨zs ++ ys, fun _ ha => (List.mem_append.mp ha).elim (fun h => hz h)
        (fun h => sy h), by rw [List.length_append,lz,ly]; rfl, ?_⟩
      rw [chunks, ← lz, List.take_left, List.drop_left, check_cons]
      refine ⟨⟨u,?_,?_⟩,good⟩
      · have same : decorate (assign zs) 0 m.body = y := by simpa using eq [] []
        rw [instantiate_eq _ _ _ lz,same]
        exact hu
      · have mem : m.id ∈ b.ids := by
          rw [ids, List.mem_eraseDups]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨m,hm,by simp⟩)
        rw [c.agree _ mem]
        exact r.test ((c.out _ mem).less (by omega)) sub

private theorem Context.meets (c : Context b A L σ τ) (anchor : b.fixedNodes ⊆ A)
    (any : Input.any ∈ A) (want : Meets σ b.requests) : Meets τ b.requests := by
  intro q hq
  have mem : q.1 ∈ b.ids := by
    rw [ids, List.mem_eraseDups]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have ps : pins q.2 ⊆ A := fun _ hx =>
    anchor (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,hx⟩))
  have rel : Rel A L 1 b.depth (σ q.1).ty (τ q.1).ty := by
    rw [c.agree _ mem]
    exact .arr (c.arg _ mem) (.opaqueTy (c.out _ mem))
  have ok := rel.test (pinned_seen ps any) ((input_exact _ _).mpr (want q hq))
  rw [fixed ps] at ok
  exact (input_exact _ _).mp ok

private theorem score_bound {xs : List Input} (len : xs.length = b.slots)
    (sub : xs ⊆ pool L (4 ^ b.capacity)) :
    score xs ≤ 2 ^ (2 ^ (2 * b.capacity) + b.slots) := by
  have le := score_le sub
  rw [len] at le
  apply Nat.le_trans le
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (2 ^ (2 * b.capacity))), Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (width_le _)

/-- One common finite model for all recursive signatures, all nested
    binders and any simultaneous upper bounds requested by the client. -/
theorem small_model (b : Problem) (sat : b.Solvable) :
    ∃ xs, b.Model xs ∧ xs.length = b.slots ∧
      score xs ≤ 2 ^ (2 ^ (2 * b.capacity) + b.slots) := by
  obtain ⟨σ,typed,want⟩ := sat
  obtain ⟨ws,ok⟩ := (block_exact _ _ _ _).mpr typed
  let P := pack b.ids σ ws.flatten
  have len : P.length = b.slots := by simp [P,pack,slots,local_size ok,Nat.add_assoc]
  let A := Input.any :: (b.fixedNodes ++ P.flatMap (prefixNodes b.depth))
  let L := A.flatMap label ++ b.ambient.flatMap labels ++
    b.members.flatMap (fun m => names m.body)
  let Q := pool L (4 ^ b.capacity)
  have size : A.length ≤ b.capacity := by
    simp only [A,List.length_cons,List.length_append,prefixes_length,len,capacity]
    have := Nat.mul_le_mul_left b.slots (width_le b.depth)
    omega
  have legal : ∀ a ∈ A, Legal L a := by
    intro a ha
    cases a with
    | field k x =>
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_,ha,by simp [label]⟩))
    | _ => trivial
  have range (x) : shrink A x ∈ Q := shrink_mem A L legal size x
  have anchor : b.fixedNodes ⊆ A := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have seen : ∀ x ∈ P, Seen A L b.depth x := fun x hx y hy _ =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hy⟩))
  let τ := types b.ids (pack b.ids (compact A σ) [])
  have c : Context b A L σ τ := by
    constructor
    · intro i t ht
      have mem := List.mem_of_getElem? ht
      refine ⟨t,ht,ground ?_ ?_ (by simp [A]) ?_⟩
      · exact fun _ h => anchor (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,mem,h⟩))
      · exact fun _ h => List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,mem,h⟩))
      · exact Nat.le.step (height_le _ _ mem)
    · exact fun _ h => types_pack h _ _
    · exact fun i h => seen _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i,h,rfl⟩)))
    · exact fun i h => seen _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i,h,rfl⟩)))
  have labs : ∀ m ∈ b.members, names m.body ⊆ L := fun m h _ z =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨m,h,z⟩)
  obtain ⟨ys,sub,ly,check⟩ := transfer c labs range (fun _ h => h)
    (fun _ h => seen _ (List.mem_append_right _ h)) ok
  let xs := pack b.ids (compact A σ) ys
  have lx : xs.length = b.slots := by simp [xs,pack,slots,ly,Nat.add_assoc]
  refine ⟨xs,?_,lx,score_bound (L := L) lx ?_⟩
  · unfold Model decode xs
    rw [drop_pack,types_independent]
    exact ⟨check,c.meets anchor (by simp [A]) want⟩
  · intro a ha
    simp only [xs,pack,List.mem_append,List.mem_map] at ha
    rcases ha with ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | h)
    · exact range _
    · exact range _
    · exact sub h

end Fresh.RecBlock.Problem
