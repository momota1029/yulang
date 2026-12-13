import Fresh.UnionHead

/-! First pass of Kosaraju. Every cut of the reverse finishing order
    records which components can still reach unfinished vertices.
    An active ancestor witnesses any such crossing. -/
namespace Fresh.FlowOrder
open Components (Path Graph)
open Interval.UnionFlow (next mem_next remaining spend)
open Interval.UnionFlow.Returns
open Mono (Index)

def Mutual (g : Graph) (i j : Nat) := Path g i j ∧ Path g j i

def Cross (g : Graph) (done later : List Nat) :=
  ∀ i ∈ done, ∀ j, j ∉ done → Path g i j → ∃ x ∈ later, Mutual g i x

structure State where
  seen : Index Nat := .empty
  order : List Nat := []
  pops : Nat := 0

structure Ready (g : Graph) (active : List Nat) (s : State) : Prop where
  distinct : s.order.Nodup
  marked : ∀ i, (s.seen.read i).isSome ↔ i ∈ s.order ∨ i ∈ active
  apart : ∀ i ∈ active, i ∉ s.order
  edges : ∀ i ∈ s.order, ∀ j, (i,j) ∈ g → j ∈ s.order ∨ j ∈ active
  cuts : ∀ xs ys, s.order = xs ++ ys → Cross g ys (xs ++ active)

variable {g : Graph} {s : State} {a : List Nat} {v : Nat}

theorem empty (g) : Ready g [] {} := by
  constructor
  · exact .nil
  · simp
  · simp
  · simp
  · intro xs ys eq
    change [] = xs ++ ys at eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    simp [Cross]

theorem enter (r : Ready g a s) (fresh : (s.seen.read v).isSome = false) (n) :
    Ready g (v::a) {s with seen := s.seen.write v n} := by
  have miss : v ∉ s.order := fun m => Bool.noConfusion (fresh.symm.trans ((r.marked _).mpr (.inl m)))
  constructor
  · exact r.distinct
  · intro i
    by_cases eq : i = v <;> simp [eq,r.marked]
  · exact List.forall_mem_cons.mpr ⟨miss,r.apart⟩
  · exact fun i m j e => (r.edges i m j e).imp_right (List.mem_cons_of_mem v)
  · intro xs ys eq i m j no h
    obtain ⟨x,u,path⟩ := r.cuts xs ys eq i m j no h
    exact ⟨x,List.mem_append.mpr ((List.mem_append.mp u).imp_right (List.mem_cons_of_mem v)),path⟩

theorem leave (r : Ready g (v::a) s) (uniq : v ∉ a) (parents : ∀ x ∈ a, Path g x v)
    (children : ∀ j, (v,j) ∈ g → j ∈ s.order ∨ j ∈ v::a) :
    Ready g a {s with order := v::s.order} := by
  have closed (i) (m : i ∈ v::s.order) (j) (e : (i,j) ∈ g) : j ∈ v::s.order ∨ j ∈ a := by
    have h : j ∈ s.order ∨ j ∈ v::a := by
      rcases List.mem_cons.mp m with rfl|u
      · exact children j e
      exact r.edges i u j e
    simp only [List.mem_cons] at h ⊢
    exact h.elim (fun u => .inl (.inr u)) (Or.imp_left Or.inl)
  have climbs (j) (h : Path g v j) : j ∈ v::s.order ∨ ∃ x ∈ a, Path g v x := by
    induction h with
    | refl => exact .inl (.head _)
    | next p e ih =>
      rcases ih with m|hit
      · exact (closed _ m _ e).imp_right fun u => ⟨_,u,p.next e⟩
      exact .inr hit
  refine ⟨List.nodup_cons.mpr ⟨r.apart v (.head _),r.distinct⟩,?_,?_,closed,?_⟩
  · intro i
    simp only [r.marked,List.mem_cons,or_assoc,or_left_comm]
  · intro i m hit
    rcases List.mem_cons.mp hit with eq|old
    · exact False.elim (uniq (eq ▸ m))
    exact r.apart i (.tail _ m) old
  · intro xs ys eq
    cases xs with
    | cons x xs =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      intro i m j no path
      obtain ⟨u,mem,same⟩ := r.cuts xs ys h i m j no path
      exact ⟨u,by simpa only [List.mem_cons,List.mem_append,or_assoc,or_left_comm] using mem,same⟩
    | nil =>
      change v::s.order = ys at eq
      subst ys
      intro i m j no path
      have top (p : Path g v j) : ∃ x ∈ a, Mutual g v x := by
        obtain ⟨x,u,q⟩ := (climbs j p).resolve_left no
        exact ⟨x,u,q,parents x u⟩
      rcases List.mem_cons.mp m with rfl|old
      · exact top path
      obtain ⟨x,u,h,l⟩ := r.cuts [] s.order rfl i old j
        (fun e => no (.tail _ e)) path
      rcases List.mem_cons.mp u with rfl|ma
      · obtain ⟨y,w,b,c⟩ := top (l.trans path)
        exact ⟨y,w,h.trans b,c.trans l⟩
      exact ⟨x,ma,h,l⟩

def visit (adj : Nat → List Nat) (label : Nat) : Nat → List Nat → State → State
  | 0,_,s | _,[],s => s
  | fuel+1,i::is,s =>
    let t := {s with pops := s.pops+1}
    if (s.seen.read i).isSome then visit adj label fuel is t
    else
      let m := visit adj label fuel (adj i) {t with seen := s.seen.write i label}
      visit adj label fuel is {m with order := i::m.order}

def potential (g : Graph) (a : List Nat) (s : State) :=
  (remaining g (a ++ s.order)).length

theorem potential_le (g a s) : potential g a s ≤ g.length := List.length_filter_le ..

theorem spent (r : Ready g a s) (miss : (s.seen.read v).isSome = false) :
    potential g (v::a) s + (next g v).length = potential g a s := by
  exact spend _ _ _ (fun m => Bool.noConfusion
    (miss.symm.trans ((r.marked _).mpr (List.mem_append.mp m).symm)))

theorem moved (g a s v) :
    potential g a {s with order := v::s.order} = potential g (v::a) s := by
  unfold potential remaining
  congr 1
  apply List.filter_congr
  intro e _
  simp only [List.mem_cons,List.mem_append,or_assoc,or_left_comm]

structure Finished (g : Graph) (a todo : List Nat) (start out : State) : Prop where
  ready : Ready g a out
  extendsOrder : ∃ xs, out.order = xs ++ start.order
  covers : ∀ i ∈ todo, i ∈ out.order ∨ i ∈ a
  lower : start.pops ≤ out.pops
  bound : out.pops + potential g a out ≤ start.pops + todo.length + potential g a start

theorem Finished.keeps {xs t} (h : Finished g a xs s t) : s.order ⊆ t.order := by
  obtain ⟨l,eq⟩ := h.extendsOrder
  rw [eq]
  exact List.subset_append_right ..

theorem finished (g n fuel a todo s) (r : Ready g a s)
    (parents : ∀ i ∈ todo, ∀ x ∈ a, Path g x i)
    (enough : todo.length + potential g a s ≤ fuel) :
    Finished g a todo s (visit (next g) n fuel todo s) := by
  induction fuel generalizing a todo s with
  | zero =>
    have eq : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    exact ⟨r,⟨[],rfl⟩,by simp,Nat.le_refl _,Nat.le_refl _⟩
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨r,⟨[],rfl⟩,by simp,Nat.le_refl _,Nat.le_refl _⟩
    | cons i is =>
      rw [List.length_cons] at enough
      obtain ⟨up,rest⟩ := List.forall_mem_cons.mp parents
      let t := {s with pops := s.pops+1}
      have rt : Ready g a t := ⟨r.distinct,r.marked,r.apart,r.edges,r.cuts⟩
      rw [visit]
      split
      next hit =>
        have h := ih a is t rt rest (by change is.length + potential g a s ≤ fuel; omega)
        refine ⟨h.ready,h.extendsOrder,List.forall_mem_cons.mpr
          ⟨((r.marked i).mp hit).imp_left (fun m => h.keeps m),h.covers⟩,?_,?_⟩
        · exact Nat.le_trans (Nat.le_succ _) h.lower
        · rw [List.length_cons,Nat.add_comm is.length,← Nat.add_assoc s.pops 1 is.length]
          exact h.bound
      next miss =>
        have no := Bool.eq_false_iff.mpr miss
        have uniq : i ∉ a := fun m => miss ((r.marked i).mpr (.inr m))
        let u := {t with seen := s.seen.write i n}
        let m := visit (next g) n fuel (next g i) u
        have pay := spent r no
        have sub : Finished g (i::a) (next g i) u m := by
          refine ih _ _ _ (enter rt no _) ?_ ?_
          · intro y e x active
            have edge := (mem_next ..).mp e
            rcases List.mem_cons.mp active with rfl|p
            · exact .next .refl edge
            exact (up _ p).next edge
          change (next g i).length + potential g (i::a) s ≤ fuel
          omega
        let b := {m with order := i::m.order}
        have ok : Ready g a b := leave sub.ready uniq up
          (fun j e => sub.covers _ ((mem_next ..).mpr e))
        have used := sub.bound
        change m.pops + potential g (i::a) m ≤
          s.pops + 1 + (next g i).length + potential g (i::a) s at used
        have lb : s.pops + 1 ≤ m.pops := sub.lower
        have move : potential g a b = potential g (i::a) m := moved ..
        have res := ih a is b ok rest (by omega)
        refine ⟨res.ready,?_,List.forall_mem_cons.mpr ⟨.inl (res.keeps (.head _)),res.covers⟩,
          Nat.le_trans (by exact Nat.le_trans (Nat.le_succ _) lb) res.lower,?_⟩
        · obtain ⟨xs,h⟩ := sub.extendsOrder
          obtain ⟨ys,l⟩ := res.extendsOrder
          refine ⟨ys ++ i::xs,?_⟩
          rw [l,List.append_assoc]
          change ys ++ i::m.order = _
          rw [h]; rfl
        have final := res.bound
        change _ ≤ m.pops + is.length + potential g a b at final
        apply Nat.le_trans final
        rw [List.length_cons]
        omega

/-- The second pass also reuses the traversal. Only previously unseen
    vertices reachable from one of the supplied roots receive the label. -/
def Painted (g : Graph) (n : Nat) (todo : List Nat) (s t : State) :=
  ∀ j, t.seen.read j = s.seen.read j ∨
    s.seen.read j = none ∧ t.seen.read j = some n ∧ ∃ i ∈ todo, Path g i j

theorem Painted.then_ {n xs ys zs t u} (l : Painted g n xs s t) (r : Painted g n ys t u)
    (a : ∀ i ∈ xs, ∃ k ∈ zs, Path g k i) (b : ∀ i ∈ ys, ∃ k ∈ zs, Path g k i) :
    Painted g n zs s u := by
  intro j
  rcases r j with eq | ⟨miss,hit,i,m,path⟩
  · rw [eq]
    rcases l j with old|⟨h,w,i,m,path⟩
    · exact .inl old
    obtain ⟨k,d,v⟩ := a i m
    exact .inr ⟨h,w,k,d,v.trans path⟩
  have old := (l j).resolve_right (fun h => by rw [miss] at h; simp at h)
  obtain ⟨k,d,v⟩ := b i m
  exact .inr ⟨old.symm.trans miss,hit,k,d,v.trans path⟩

theorem painted (g n fuel todo s) :
    Painted g n todo s (visit (next g) n fuel todo s) := by
  induction fuel generalizing todo s with
  | zero => exact fun _ => .inl rfl
  | succ fuel ih =>
    cases todo with
    | nil => exact fun _ => .inl rfl
    | cons i is =>
      let t := {s with pops := s.pops+1}
      have rest : ∀ j ∈ is, ∃ k ∈ i::is, Path g k j :=
        fun j h => ⟨j,.tail _ h,.refl⟩
      rw [visit]
      split
      · exact Painted.then_ (xs := []) (fun _ => .inl rfl) (ih is t) (by simp) rest
      next miss =>
        let u := {t with seen := s.seen.write i n}
        let m := visit (next g) n fuel (next g i) u
        have fresh : Painted g n [i] s u := by
          intro j
          simp only [u,Index.read_write]
          split
          next eq =>
            subst j
            exact .inr ⟨Option.not_isSome_iff_eq_none.mp miss,rfl,i,.head _,.refl⟩
          exact .inl rfl
        have first : Painted g n [i] s m :=
          fresh.then_ (ih (next g i) u) (fun j h => ⟨j,h,.refl⟩)
            (fun j h => ⟨i,.head _,.next .refl ((mem_next ..).mp h)⟩)
        let b := {m with order := i::m.order}
        have left : Painted g n [i] s b := first
        exact left.then_ (ih is b)
          (fun j h => by cases List.mem_singleton.mp h; exact ⟨i,.head _,.refl⟩) rest

theorem Ready.forward {i j} (ok : Ready g [] s) (m : i ∈ s.order)
    (h : Path g i j) : j ∈ s.order := by
  induction h with
  | refl => exact m
  | next _ e ih => exact (ok.edges _ ih _ e).resolve_right List.not_mem_nil

theorem Ready.hit {i} (ok : Ready g [] s) :
    (s.seen.read i).isSome ↔ i ∈ s.order := by simpa using ok.marked i

theorem length (adj n fuel todo s) :
    let t := visit adj n fuel todo s
    t.order.length + s.pops ≤ s.order.length + t.pops := by
  induction fuel generalizing todo s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases todo with
    | nil => exact Nat.le_refl _
    | cons i is =>
      let t := {s with pops := s.pops+1}
      rw [visit]
      split
      · have h := ih is t
        dsimp only [t] at h ⊢
        omega
      · let u := {t with seen := s.seen.write i n}
        let m := visit adj n fuel (adj i) u
        have h := ih (adj i) u
        have l := ih is {m with order := i::m.order}
        dsimp only [u,t,m,List.length_cons] at h l ⊢
        omega

def adjacency (g : Graph) := let t := Heads.build g; Heads.row t

theorem adjacency_eq (g) : adjacency g = next g := funext (Heads.row_eq g)

def first (g : Graph) (roots : List Nat) :=
  visit (adjacency g) 0 (roots.length + g.length) roots {}

theorem ordered (g roots) :
    let t := first g roots
    Ready g [] t ∧ roots ⊆ t.order ∧ t.order.length ≤ t.pops ∧
      t.pops ≤ roots.length + g.length := by
  have h := finished g 0 (roots.length + g.length) [] roots {} (empty g)
    (by simp) (Nat.add_le_add_left (potential_le ..) _)
  simp only [first,adjacency_eq]
  have l := length (next g) 0 (roots.length + g.length) roots {}
  refine ⟨h.ready,fun _ m => (h.covers _ m).resolve_right List.not_mem_nil,by simpa using l,?_⟩
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h.bound)
    (by simpa using Nat.add_le_add_left (potential_le g [] {}) roots.length)

end Fresh.FlowOrder
