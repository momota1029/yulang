import Fresh.ScriptSuffix

/-! §5.3. The operations of a collapsed call or resumption need not
    occur in the order of their row. Compute possible ordered pairs,
    allowing any finite unfolding of calls in the same component.
    Paths, sites and already summarized callees are inputs. -/
namespace Fresh.ScriptOrder
open Components Interval.UnionFlow ScriptSuffix

structure Block where
  graph : Graph
  sends : List (Nat × Nat)
  calls : List Nat
  inner : List (Nat × Nat × Nat)

variable {b : Block} {x y i j k l : Nat}

def ops (b : Block) := b.sends.map Prod.snd

def sites (b : Block) (x : Nat) :=
  b.calls ++ (b.sends.filter (fun p => p.2 == x)).map Prod.fst

theorem site : i ∈ sites b x ↔ i ∈ b.calls ∨ (i,x) ∈ b.sends := by
  simp [sites,List.mem_map]

/-- One positive-length path. Re-entering a site requires a cycle. -/
def Strict (g : Graph) (i j : Nat) := ∃ k, (i,k) ∈ g ∧ Path g k j

theorem prefix_path {g : Graph} (a : Path g i j) (z : Strict g j k) : Strict g i k := by
  induction a with
  | refl => exact z
  | next _ edge ih =>
    obtain ⟨_,e,p⟩ := z
    exact ih ⟨_,edge,(Path.next .refl e).trans p⟩

theorem suffix_path {g : Graph} (a : Strict g i j) (z : Path g j k) : Strict g i k := by
  obtain ⟨_,e,p⟩ := a
  exact ⟨_,e,p.trans z⟩

def inside (b : Block) (x y : Nat) :=
  b.inner.any fun (pc,u,v) =>
    u == x && v == y && b.sends.contains (pc,x) && b.sends.contains (pc,y)

/-- A single traversal per source operation, shared by all targets.
    Recursion sites can emit any effect of their component. -/
def row (b : Block) (x : Nat) : List Nat :=
  if x ∈ ops b then
    let seen := after b.graph (sites b x)
    (ops b).filter fun y =>
      inside b x y || (sites b y).any fun j => seen.contains j
  else []

theorem row_spec : y ∈ row b x ↔
    x ∈ ops b ∧ y ∈ ops b ∧
    ((∃ i, (i,x,y) ∈ b.inner ∧ (i,x) ∈ b.sends ∧ (i,y) ∈ b.sends) ∨
      ∃ i ∈ sites b x, ∃ j ∈ sites b y, Strict b.graph i j) := by
  by_cases h : x ∈ ops b
  · simp only [row,h,ite_true,true_and,List.mem_filter,Bool.or_eq_true,inside,
      List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
      ScriptSuffix.exact,Later,Strict]
    apply and_congr_right
    intro _
    apply or_congr
    · constructor
      · rintro ⟨i,a,c,m,⟨⟨rfl,rfl⟩,s⟩,t⟩
        exact ⟨i,m,s,t⟩
      · rintro ⟨i,m,s,t⟩
        exact ⟨i,_,_,m,⟨⟨rfl,rfl⟩,s⟩,t⟩
    · constructor
      · rintro ⟨j,q,i,p,e⟩
        exact ⟨i,p,j,q,e⟩
      · rintro ⟨i,p,j,q,e⟩
        exact ⟨j,q,i,p,e⟩
  · simp [row,h]

/-- Abstract executions record nonempty observations, with arbitrary
    silent paths between them. A block may contribute a single send,
    an ordered pair from a nested summary, or a recursive execution. -/
inductive Run (b : Block) : Nat → Nat → List Nat → Prop
  | send {i x : Nat} (visible : (i,x) ∈ b.sends) : Run b i i [x]
  | nested {i x y : Nat} (pair : (i,x,y) ∈ b.inner) (first : (i,x) ∈ b.sends)
      (second : (i,y) ∈ b.sends) : Run b i i [x,y]
  | call {i j k : Nat} (atSite : i ∈ b.calls) (body : Run b j k xs) : Run b i i xs
  | seq {i j k l : Nat} (left : Run b i j xs) (gap : Strict b.graph j k)
      (right : Run b k l ys) : Run b i l (xs ++ ys)

theorem Run.path {xs} (run : Run b i j xs) : Path b.graph i j := by
  induction run with
  | seq _ gap _ left right =>
    obtain ⟨_,e,p⟩ := gap
    exact ((left.next e).trans p).trans right
  | _ => exact .refl

theorem bounds {xs} (run : Run b i j xs) (mem : x ∈ xs) :
    x ∈ ops b ∧ ∃ a ∈ sites b x, Path b.graph i a ∧ Path b.graph a j := by
  have atom : ∀ a, (a,x) ∈ b.sends → x ∈ ops b ∧
      ∃ p ∈ sites b x, Path b.graph a p ∧ Path b.graph p a :=
    fun a h => ⟨List.mem_map.mpr ⟨_,h,rfl⟩,a,site.mpr (.inr h),.refl,.refl⟩
  induction run with
  | send h => cases List.mem_singleton.mp mem; exact atom _ h
  | nested _ a z =>
    simp at mem
    rcases mem with rfl | rfl
    · exact atom _ a
    · exact atom _ z
  | call h _ ih => exact ⟨(ih mem).1,_,site.mpr (.inl h),.refl,.refl⟩
  | seq r gap t left right =>
    obtain ⟨_,e,p⟩ := gap
    have mid := (Path.next .refl e).trans p
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨o,s,w,h,l⟩ := left m
      exact ⟨o,s,w,h, (l.trans mid).trans t.path⟩
    · obtain ⟨o,s,w,h,l⟩ := right m
      exact ⟨o,s,w, (r.path.trans mid).trans h,l⟩

theorem sound {xs} (run : Run b i j xs) :
    xs.Pairwise (fun x y => y ∈ row b x) := by
  induction run with
  | send => simp
  | @nested i x y h a z =>
    have p : y ∈ row b x := row_spec.mpr ⟨List.mem_map.mpr ⟨_,a,rfl⟩,
      List.mem_map.mpr ⟨_,z,rfl⟩,.inl ⟨_,h,a,z⟩⟩
    simpa using p
  | call _ _ ih => exact ih
  | seq left gap right u v =>
    refine List.pairwise_append.mpr ⟨u,v,?_⟩
    intro x hx y hy
    obtain ⟨a,s,f,_,p⟩ := bounds left hx
    obtain ⟨z,t,l,q,_⟩ := bounds right hy
    exact row_spec.mpr ⟨a,z,.inr ⟨s,f,t,l,suffix_path (prefix_path p gap) q⟩⟩

theorem singleton (op : x ∈ ops b) (pos : i ∈ sites b x) : Run b i i [x] := by
  rcases site.mp pos with c | s
  · obtain ⟨⟨pc,o⟩,h,rfl⟩ := List.mem_map.mp op
    exact .call c (.send h)
  · exact .send s

/-- Every reported pair has a witness using at most two singleton
    expansions. No enumeration of recursive call paths is required. -/
theorem exact : y ∈ row b x ↔ ∃ i j, Run b i j [x,y] := by
  constructor
  · rintro m
    obtain ⟨a,z,inner | later⟩ := row_spec.mp m
    · obtain ⟨_,p,u,v⟩ := inner
      exact ⟨_,_,.nested p u v⟩
    · obtain ⟨_,p,_,q,e⟩ := later
      exact ⟨_,_,Run.seq (singleton a p) e (singleton z q)⟩
  · rintro ⟨_,_,h⟩
    simpa using sound h

theorem least {r : Nat → Nat → Prop} :
    (∀ i j xs, Run b i j xs → xs.Pairwise r) ↔
      ∀ a z, z ∈ row b a → r a z := by
  constructor
  · intro h a z m
    obtain ⟨i,j,run⟩ := exact.mp m
    simpa using h i j _ run
  · intro h _ _ _ t
    exact (sound t).imp (fun {a z} m => h a z m)

/-- Seed every outgoing edge of an eligible instruction once, even
    when that instruction can issue several requests. -/
def seeds (b : Block) (x : Nat) :=
  (b.graph.filter fun e => (sites b x).contains e.1).map Prod.snd

def scan (b : Block) (x : Nat) := walk b.graph [] (seeds b x)

theorem visited : j ∈ (scan b x).seen ↔ j ∈ after b.graph (sites b x) := by
  change j ∈ reach b.graph (seeds b x) ↔ _
  rw [path,ScriptSuffix.exact]
  simp only [seeds,List.mem_map,List.mem_filter,List.contains_iff_mem,Prod.exists,Later]
  constructor
  · rintro ⟨k,⟨i,t,⟨e,m⟩,rfl⟩,p⟩
    exact ⟨i,m,t,e,p⟩
  · rintro ⟨i,m,k,e,p⟩
    exact ⟨k,⟨i,k,⟨e,m⟩,rfl⟩,p⟩

def search (b : Block) (x : Nat) :=
  let s := (scan b x).seen
  let all := b.calls.any fun i => s.contains i
  if x ∈ ops b then
    (b.sends.filter fun p => all || s.contains p.1 || inside b x p.2).map Prod.snd
  else []

theorem search_exact : y ∈ search b x ↔ y ∈ row b x := by
  by_cases h : x ∈ ops b
  · simp only [search,row,h,ite_true]
    simp only [List.mem_map,List.mem_filter,List.any_eq_true,
      Bool.or_eq_true,List.contains_iff_mem,Prod.exists,visited,site,ops]
    constructor
    · rintro ⟨i,w,⟨q,o⟩,rfl⟩
      refine ⟨⟨i,w,q,rfl⟩,?_⟩
      rcases o with ((⟨j,c,t⟩ | t) | t)
      · exact .inr ⟨j,.inl c,t⟩
      · exact .inr ⟨i,.inr q,t⟩
      · exact .inl t
    · rintro ⟨⟨i,w,q,rfl⟩,u | ⟨j,c | c,t⟩⟩
      · exact ⟨i,w,⟨q,.inr u⟩,rfl⟩
      · exact ⟨i,w,⟨q,.inl (.inl ⟨j,c,t⟩)⟩,rfl⟩
      · exact ⟨j,w,⟨c,.inl (.inr t)⟩,rfl⟩
  · simp [search,row,h]

theorem per_op (b : Block) (x : Nat) : (scan b x).pops ≤ 2 * b.graph.length := by
  have z : (seeds b x).length ≤ b.graph.length := by
    rw [seeds,List.length_map]
    exact List.length_filter_le ..
  exact Nat.le_trans (linear b.graph (seeds b x)) (by omega)

def pops (b : Block) (keys : List Nat) := (keys.map fun x => (scan b x).pops).sum

theorem compile (b : Block) (keys : List Nat) :
    (∀ a z, z ∈ search b a ↔ ∃ i j, Run b i j [a,z]) ∧
    (∀ i j xs, Run b i j xs → xs.Pairwise (fun x y => y ∈ search b x)) ∧
    pops b keys ≤ keys.length * (2 * b.graph.length) := by
  refine ⟨fun _ _ => search_exact.trans exact,fun _ _ _ t =>
    (sound t).imp (fun m => search_exact.mpr m),?_⟩
  induction keys with
  | nil => simp [pops]
  | cons x xs ih =>
    have h := per_op b x
    simp only [pops,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

end Fresh.ScriptOrder
