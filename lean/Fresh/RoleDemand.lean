import Fresh.UnionInterval

/-! §6.3. Within one scope, expand identity-argument role prerequisites
    and coalesce requests before choosing implementations. Each input
    position can have its own witness, including one found only in the
    upper bounds. Output names never participate in that test. -/
namespace Fresh.RoleDemand
open Components
open Interval.UnionFlow (reach path)

structure Bounds where
  center : Nat
  lower : List Nat := []
  upper : List Nat := []
  lowerTerms : List Nat := []
  upperTerms : List Nat := []
  deriving Repr

def Bounds.vars (b : Bounds) := b.center :: (b.lower ++ b.upper)

structure Demand where
  role : Nat
  inputs : List Bounds
  outputs : List (Nat × Bounds) := []
  deriving Repr

abbrev Table := Nat → Demand
/-- Source occurrence and the role it needs. -/
abbrev Id := Nat × Nat
abbrev Labels := Id → Id

def expand (g : Graph) (d : Table) (sites : List Nat) :=
  sites.flatMap fun i => (reach g [(d i).role]).map (fun r => (i,r))

theorem expand_exact (g d sites i r) :
    (i,r) ∈ expand g d sites ↔ i ∈ sites ∧ Path g (d i).role r := by
  simp [expand,path]

def mentions (d : Table) (x : Id) (k : Nat) :=
  ((d x.1).inputs[k]?.map Bounds.vars).getD []

inductive Column where
  | input (position : Nat)
  | output (name : Nat)
  deriving DecidableEq

structure Item where
  origin : Id
  column : Column
  bound : Bounds

def fields (d : Table) (x : Id) : List Item :=
  let a := (d x.1).inputs.zipIdx.map fun p => Item.mk x (.input p.2) p.1
  if x.2 = (d x.1).role then
    a ++ (d x.1).outputs.map fun p => Item.mk x (.output p.1) p.2
  else a

theorem from_site {d x v} (m : v ∈ fields d x) : v.origin = x := by
  simp only [fields] at m
  split at m <;> simp only [List.mem_append,List.mem_map] at m
  · rcases m with (⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> rfl
  · obtain ⟨_,_,rfl⟩ := m
    rfl

/-- The only new variable equalities in this step come from columns
    that already share a label. Equal concrete endpoints, subtyping
    edges, or a guess about the next impl cannot trigger a merge. -/
def ties (d : Table) (xs : List Id) (c : Labels) : Graph :=
  let cols := xs.flatMap (fields d)
  cols.flatMap fun a => cols.filterMap fun b =>
    if c a.origin = c b.origin ∧ a.column = b.column then
      some (a.bound.center,b.bound.center)
    else none

theorem tied {d xs c e} : e ∈ ties d xs c ↔
    ∃ a ∈ xs.flatMap (fields d), ∃ b ∈ xs.flatMap (fields d),
      (c a.origin = c b.origin ∧ a.column = b.column) ∧
      (a.bound.center,b.bound.center) = e := by
  simp only [ties,List.mem_flatMap,List.mem_filterMap]
  simp

def Related (g : Graph) (u v : Nat) := Path g u v

instance (g u v) : Decidable (Related g u v) :=
  if h : u = v then isTrue (h ▸ Path.refl) else
    decidable_of_iff (v ∈ reach g [u]) (by simp [path,Related])

def SharesVia (g : Graph) (d : Table) (xs : List Id) (c : Labels) (x y : Id) :=
  x.2 = y.2 ∧ (d x.1).inputs.length = (d y.1).inputs.length ∧
    ∀ k ∈ List.range (d x.1).inputs.length,
    ∃ a ∈ xs, c a = c x ∧ ∃ b ∈ xs, c b = c y ∧
      ∃ v ∈ mentions d a k, ∃ u ∈ mentions d b k, Related g v u

instance (g d xs c x y) : Decidable (SharesVia g d xs c x y) := by
  unfold SharesVia
  infer_instance

abbrev Shares (d : Table) (xs : List Id) (c : Labels) := SharesVia (ties d xs c) d xs c

def Closed (d : Table) (xs : List Id) (c : Labels) :=
  ∀ x ∈ xs, ∀ y ∈ xs, Shares d xs c x y → c x = c y

def Finer (xs : List Id) (c t : Labels) :=
  ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → t x = t y

variable {d : Table} {xs : List Id} {c t : Labels} {x y : Id}

theorem ties_mono {ys} (sub : xs ⊆ ys) (fine : Finer xs c t) :
    ties d xs c ⊆ ties d ys t := by
  intro e m
  obtain ⟨a,ma,b,mb,⟨eq,col⟩,rfl⟩ := tied.mp m
  have part {v} (h : v ∈ xs.flatMap (fields d)) :
      v ∈ ys.flatMap (fields d) ∧ v.origin ∈ xs := by
    obtain ⟨z,m,f⟩ := List.mem_flatMap.mp h
    exact ⟨List.mem_flatMap.mpr ⟨z,sub m,f⟩,from_site f ▸ m⟩
  exact tied.mpr ⟨a,(part ma).1,b,(part mb).1,
    ⟨fine _ (part ma).2 _ (part mb).2 eq,col⟩,rfl⟩

theorem Shares.mono (h : Shares d xs c x y) (fine : Finer xs c t)
    (hx : x ∈ xs) (hy : y ∈ xs) : Shares d xs t x y := by
  refine ⟨h.1,h.2.1,fun k m => ?_⟩
  obtain ⟨a,ma,e,b,mb,f,v,mv,u,mu,r⟩ := h.2.2 k m
  exact ⟨a,ma,fine _ ma _ hx e,b,mb,fine _ mb _ hy f,v,mv,u,mu,
    Path.mono r (ties_mono (fun _ i => i) fine)⟩

/-- Capture the two representatives once at the time of merging. -/
@[noinline] def fuse (c : Labels) (fromId toId i : Id) : Id :=
  let here := c i
  if here = fromId then toId else here

theorem fuse_least (closed : Closed d xs t) (fine : Finer xs c t)
    (hx : x ∈ xs) (hy : y ∈ xs) (s : Shares d xs c x y) :
    Finer xs (fuse c (c y) (c x)) t := by
  have eq := closed x hx y hy (Shares.mono s fine hx hy)
  intro a ma b mb h
  simp only [fuse] at h
  split at h <;> split at h
  · exact (fine a ma y hy (by assumption)).trans (fine b mb y hy (by assumption)).symm
  · exact (fine a ma y hy (by assumption)).trans (eq.symm.trans (fine x hx b mb h))
  · exact (fine a ma x hx h).trans (eq.trans (fine b mb y hy (by assumption)).symm)
  · exact fine a ma b mb h

def pairs (xs : List Id) := xs.flatMap fun a => xs.map (fun b => (a,b))

theorem pair (x y xs) : (x,y) ∈ pairs xs ↔ x ∈ xs ∧ y ∈ xs := by
  simp [pairs]

def enabled (d : Table) (xs : List Id) (c : Labels) (g : Graph) (p : Id × Id) :=
  decide (c p.1 ≠ c p.2 ∧ SharesVia g d xs c p.1 p.2)

theorem enabled_iff (d xs c a b) : enabled d xs c (ties d xs c) (a,b) = true ↔
    c a ≠ c b ∧ Shares d xs c a b := decide_eq_true_iff

structure Result where
  labels : Labels
  merges : Nat

def Result.bump (r : Result) : Result := {r with merges := r.merges+1}

/-- Each successful merge retires a label. No iteration cap is needed. -/
def run (d : Table) (xs live : List Id) (c : Labels) (ok : ∀ x ∈ xs, c x ∈ live) : Result :=
  match hit : (pairs xs).find? (enabled d xs c (ties d xs c)) with
  | none => ⟨c,0⟩
  | some (a,b) =>
    have m := (pair a b xs).mp (List.mem_of_find?_eq_some hit)
    have ne := ((enabled_iff ..).mp (List.find?_some hit)).1
    (run d xs (live.filter (· != c b)) (fuse c (c b) (c a)) (by
      intro i mi
      rw [List.mem_filter]
      simp only [fuse]
      split
      · exact ⟨ok _ m.1,by simpa using ne⟩
      · exact ⟨ok _ mi,by simp [*]⟩)).bump
termination_by live.length
decreasing_by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨_,ok _ m.2,by simp⟩

def group (d : Table) (xs : List Id) := run d xs xs id fun _ m => m

theorem run_exact (d xs live c ok) :
    let r := run d xs live c ok
    Closed d xs r.labels ∧ (∀ t, Closed d xs t → Finer xs c t → Finer xs r.labels t) ∧
      r.merges + (if xs = [] then 0 else 1) ≤ live.length := by
  fun_induction run with
  | case1 =>
    rename_i live c ok hit
    refine ⟨?_,fun _ _ h => h,?_⟩
    · intro x mx y my s
      apply Decidable.byContradiction
      intro ne
      exact List.find?_eq_none.mp hit _ ((pair ..).mpr ⟨mx,my⟩)
        ((enabled_iff ..).mpr ⟨ne,s⟩)
    · simp only [Nat.zero_add]
      split
      · omega
      next ne =>
        obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil xs ne
        exact List.length_pos_of_mem (ok x m)
  | case2 =>
    rename_i live c ok a b hit m ne ih
    refine ⟨ih.1,fun t closed h => ih.2.1 t closed
      (fuse_least closed h m.1 m.2 ((enabled_iff ..).mp (List.find?_some hit)).2),?_⟩
    have lt : (live.filter (· != c b)).length < live.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,ok b m.2,by simp⟩
    have h := ih.2.2
    simp only [Result.bump]
    omega

theorem stable (d xs) : Closed d xs (group d xs).labels :=
  (run_exact ..).1

theorem least (h : Closed d xs t) : Finer xs (group d xs).labels t :=
  (run_exact ..).2.1 _ h (by intro i _ j _ e; exact congrArg t e)

theorem exact (hx : x ∈ xs) (hy : y ∈ xs) :
    (group d xs).labels x = (group d xs).labels y ↔
      ∀ t, Closed d xs t → t x = t y :=
  ⟨fun e _ h => least h _ hx _ hy e,fun h => h _ (stable d xs)⟩

theorem bound (d xs) :
    (group d xs).merges + (if xs = [] then 0 else 1) ≤ xs.length :=
  (run_exact ..).2.2

theorem Closed.congr {ys : List Id} (h : Closed d xs t)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : Closed d ys t := by
  have sub : ys ⊆ xs := fun _ m => (same _).mpr m
  intro a ha b hb s
  apply h a (sub ha) b (sub hb)
  refine ⟨s.1,s.2.1,fun k m => ?_⟩
  obtain ⟨i,mi,e,j,mj,f,v,mv,u,mu,r⟩ := s.2.2 k m
  exact ⟨i,sub mi,e,j,sub mj,f,v,mv,u,mu,
    Path.mono r (ties_mono sub (fun _ _ _ _ => id))⟩

theorem order {ys} (same : ∀ i, i ∈ xs ↔ i ∈ ys) (hx : x ∈ xs) (hy : y ∈ xs) :
    (group d xs).labels x = (group d xs).labels y ↔
    (group d ys).labels x = (group d ys).labels y := by
  rw [exact hx hy,exact ((same _).mp hx) ((same _).mp hy)]
  exact ⟨fun h t a => h t (a.congr fun i => (same i).symm),fun h t a => h t (a.congr same)⟩

/-- Even an overlap via a third demand cannot mix different roles. -/
theorem same_role (hx : x ∈ xs) (hy : y ∈ xs)
    (h : (group d xs).labels x = (group d xs).labels y) : x.2 = y.2 := by
  have closed : Closed d xs (fun i => (0,i.2)) := fun _ _ _ _ p => Prod.ext rfl p.1
  have eq := (exact hx hy).mp h _ closed
  exact (Prod.mk.inj eq).2

/-- Membership, not the spelling of the representative, determines
    the group. Retain every source position in the original order. -/
def members (d : Table) (xs : List Id) (x : Id) :=
  let c := (group d xs).labels
  xs.filter fun y => decide (c x = c y)

theorem origins {g sites i r} (hx : x ∈ expand g d sites) :
    (i,r) ∈ members d (expand g d sites) x ↔
      i ∈ sites ∧ Path g (d i).role r ∧
      ∀ t, Closed d (expand g d sites) t → t x = t (i,r) := by
  simp only [members,List.mem_filter,decide_eq_true_eq]
  apply (and_congr_right fun m => exact hx m).trans
  rw [expand_exact,and_assoc]

/-- Named outputs belong to their declaring role. Reaching an
    identically named output via an unrelated role gives no equation. -/
def named (d : Table) (x : Id) (k : Nat) :=
  if x.2 = (d x.1).role then
    ((d x.1).outputs.filter fun p => p.1 == k).map Prod.snd
  else []

def requests (d : Table) (xs : List Id) (x : Id) (k : Nat) :=
  (members d xs x).flatMap fun y => named d y k

theorem output_exact (d xs x k b) :
    b ∈ requests d xs x k ↔ ∃ y ∈ xs,
      (group d xs).labels x = (group d xs).labels y ∧
      y.2 = (d y.1).role ∧ (k,b) ∈ (d y.1).outputs := by
  have hit (y : Id) : b ∈ named d y k ↔ y.2 = (d y.1).role ∧ (k,b) ∈ (d y.1).outputs := by
    unfold named
    split <;> simp [*,List.mem_map,Prod.exists,and_assoc]
  simp [requests,members,hit,and_assoc]

/-- Reverse implication needs an actual path. No implication follows
    from sharing a method name or from seeing the same implementation. -/
def Entails (g : Graph) (a b : Nat) :=
  ∀ P : Nat → Prop, (∀ e ∈ g, P e.1 → P e.2) → P a → P b

theorem entails_iff (g a b) : Entails g a b ↔ Path g a b := by
  constructor
  · exact fun h => h (Path g a) (fun _ m p => p.next m) .refl
  · intro path P step start
    induction path with
    | refl => exact start
    | next _ m ih => exact step _ m ih

theorem inherited (g d sites i r) :
    (i,r) ∈ expand g d sites ↔ i ∈ sites ∧ Entails g (d i).role r := by
  rw [expand_exact,entails_iff]

/-- In particular a shared variable in the upper lists suffices,
    without any hypothesis on the concrete types at either endpoint. -/
theorem shared (hx : x ∈ xs) (hy : y ∈ xs) (role : x.2 = y.2)
    (arity : (d x.1).inputs.length = (d y.1).inputs.length)
    (vars : ∀ k ∈ List.range (d x.1).inputs.length,
      ∃ v ∈ mentions d x k, v ∈ mentions d y k) :
    (group d xs).labels x = (group d xs).labels y :=
  stable d xs x hx y hy ⟨role,arity,fun k m => by
    obtain ⟨v,left,right⟩ := vars k m
    exact ⟨x,hx,rfl,y,hy,rfl,v,left,v,right,Path.refl⟩⟩

open Interval.UnionFlow (Sub Env Ty)

/-- Every endpoint is a variable or a reference to a term. Only the
    variable occurrences in the input signature are used by grouping. -/
def Bounds.lo (b : Bounds) := b.lower ++ b.lowerTerms
def Bounds.hi (b : Bounds) := b.upper ++ b.upperTerms

def Fits {α} (s : Env α) (v : Ty α) (b : Bounds) :=
  s b.center = v ∧ (∀ i ∈ b.lo, Sub (s i) v) ∧ (∀ j ∈ b.hi, Sub v (s j))

def edges (pivot : Nat) (bs : List Bounds) : Graph :=
  bs.flatMap fun b =>
    [(pivot,b.center),(b.center,pivot)] ++
      b.lo.map (fun i => (i,pivot)) ++ b.hi.map (fun j => (pivot,j))

theorem edges_exact {α} (s : Env α) (p bs) :
    (∀ e ∈ edges p bs, Sub (s e.1) (s e.2)) ↔ ∀ b ∈ bs, Fits s (s p) b := by
  simp only [edges,List.forall_mem_flatMap,List.forall_mem_append,List.forall_mem_cons,
    List.forall_mem_map,Fits]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨⟨⟨a,c,_⟩,l⟩,u⟩
    exact ⟨funext fun k => propext ⟨c k,a k⟩,l,u⟩
  · rintro ⟨eq,l,u⟩
    exact ⟨⟨by rw [eq]; exact ⟨fun _ => id,fun _ => id,by simp⟩,l⟩,u⟩

theorem cross {α} {s : Env α} {p bs i j b c}
    (ok : ∀ e ∈ edges p bs, Sub (s e.1) (s e.2))
    (a : b ∈ bs) (z : c ∈ bs) (l : i ∈ b.lo) (u : j ∈ c.hi) : Sub (s i) (s j) := by
  have h := (edges_exact ..).mp ok
  exact fun k m => (h c z).2.2 j u k ((h b a).2.1 i l k m)

theorem edge_count (p bs) : (edges p bs).length =
    (bs.map (fun b => 2 + b.lo.length + b.hi.length)).sum := by
  induction bs <;> simp_all [edges,Nat.add_assoc] <;> omega

/-- A homogeneous left fold shares the result variable with the
    next receiver. All calls use one demand, for any length. -/
def series (role : Nat) : Table := fun j =>
  {role, inputs := [{center := j+1, lower := [j]}]}

theorem chain (r n i : Nat) (m : i < n) :
    let xs := (List.range n).map (fun j => (j,r))
    let c := (group (series r) xs).labels
    c (0,r) = c (i,r) := by
  let xs := (List.range n).map (fun j => (j,r))
  have mem (j) (h : j < n) : (j,r) ∈ xs := List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    apply Eq.trans (ih (Nat.lt_of_succ_lt m))
    apply shared (mem i (Nat.lt_of_succ_lt m)) (mem _ m) rfl rfl
    intro k hk
    have eq : k = 0 := by simpa [series] using hk
    subst k
    exact ⟨i+1,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- At a resolved homogeneous operator, the private intermediate
    result slots have lower and upper bound T. Project them away.
    The final result keeps its original lower bound only. -/
def Steps {α} (t : Ty α) (u : Ty α) : List (Ty α) → Ty α → Prop
  | [], _ => False
  | [v], y => Sub u t ∧ Sub v t ∧ Sub t y
  | v::w::us, y => Sub u t ∧ Sub v t ∧ ∃ z, Sub t z ∧ Steps t z (w::us) y

theorem project {α} (t : Ty α) (us : List (Ty α)) (u v y) :
    Steps t u (v::us) y ↔ Sub u t ∧ (∀ z ∈ v::us, Sub z t) ∧ Sub t y := by
  induction us generalizing u v with
  | nil => simp [Steps]
  | cons w us ih =>
    rw [Steps]
    simp only [ih,List.forall_mem_cons]
    constructor
    · rintro ⟨l,next,z,_,_,rest,output⟩
      exact ⟨l,⟨next,rest⟩,output⟩
    · rintro ⟨l,⟨next,rest⟩,output⟩
      exact ⟨l,next,t,fun _ => id,fun _ => id,rest,output⟩

end Fresh.RoleDemand
