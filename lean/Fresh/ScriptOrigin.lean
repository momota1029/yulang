import Fresh.ScriptOrder

/-! §5.3. A saved send keeps one coordinate per enclosing invocation.
    At each shared coordinate, look for strict reachability in that
    frame, then descend using only sources in the matching child.
    A summarized recursive component provides the leaf order. -/
namespace Fresh.ScriptOrigin
open Components ScriptOrder ScriptSuffix Interval.UnionFlow

abbrev Address := List Nat
abbrev Regions := Address → Graph

/-- The current region name is the reverse of the common prefix. -/
def LaterAt (r : Regions) (leaf : Bool) : Address → Address → Address → Prop
  | _, [], [] => leaf = true
  | _, [], _::_ | _, _::_, [] => False
  | a, i::xs, j::ys => Strict (r a) i j ∨ (i = j ∧ LaterAt r leaf (j::a) xs ys)

def heads (sources : List Address) := sources.filterMap List.head?

def below (j : Nat) (sources : List Address) := sources.filterMap fun
  | [] => none
  | i::xs => if i = j then some xs else none

theorem head {ss j} : j ∈ heads ss ↔ ∃ rest, j::rest ∈ ss := by
  rw [heads, List.mem_filterMap]
  constructor
  · rintro ⟨_ | ⟨i,xs⟩,m,e⟩
    · contradiction
    · cases Option.some.inj e
      exact ⟨_,m⟩
  · rintro ⟨p,m⟩
    exact ⟨_,m,rfl⟩

theorem child {ss j p} : p ∈ below j ss ↔ j::p ∈ ss := by
  rw [below,List.mem_filterMap]
  constructor
  · rintro ⟨_ | ⟨i,xs⟩,m,e⟩
    · contradiction
    · change (if i = j then some xs else none) = some p at e
      rcases Decidable.em (i = j) with h | h
      · rw [ite_eq_left h] at e
        cases h
        cases Option.some.inj e
        exact m
      · rw [ite_eq_right h] at e
        contradiction
  · intro m
    refine ⟨_,m,?_⟩
    change (if j = j then some p else none) = some p
    exact ite_eq_left rfl

def job (g : Graph) (ss : List Address) : Block := ⟨g,[],heads ss,[]⟩

def lookup (r : Regions) (leaf : Bool) : Address → List Address → Address → Bool
  | _,ss,[] => leaf && ss.contains []
  | a,ss,j::ys =>
    let live := (scan (job (r a) ss) 0).seen
    live.contains j || lookup r leaf (j::a) (below j ss) ys

theorem region {ss g j} : j ∈ (scan (job g ss) 0).seen ↔
    ∃ i xs, i::xs ∈ ss ∧ Strict g i j := by
  rw [visited, ScriptSuffix.exact]
  simp only [Later,site,job,List.not_mem_nil,or_false,head,Strict]
  constructor
  · rintro ⟨i,⟨p,m⟩,s⟩
    exact ⟨i,p,m,s⟩
  · rintro ⟨i,p,m,s⟩
    exact ⟨i,⟨p,m⟩,s⟩

theorem query (r : Regions) (leaf : Bool) (a : Address) (ss : List Address) (t : Address) :
    lookup r leaf a ss t = true ↔ ∃ p ∈ ss, LaterAt r leaf a p t := by
  induction t generalizing a ss with
  | nil =>
    simp only [lookup,Bool.and_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨h,m⟩
      exact ⟨[],m,h⟩
    · rintro ⟨_ | ⟨i,p⟩,m,h⟩
      · exact ⟨h,m⟩
      · contradiction
  | cons j ys ih =>
    simp only [lookup, Bool.or_eq_true, List.contains_iff_mem,region,ih,child]
    constructor
    · rintro (⟨i,p,m,s⟩ | ⟨p,m,s⟩)
      · exact ⟨_,m,.inl s⟩
      · exact ⟨_,m,.inr ⟨rfl,s⟩⟩
    · rintro ⟨_ | ⟨i,p⟩,m,h⟩
      · contradiction
      · rcases h with s | ⟨rfl,s⟩
        · exact .inl ⟨i,p,m,s⟩
        · exact .inr ⟨p,m,s⟩

structure Request where
  op : Nat
  address : Address
  prior : Nat → Bool

structure Arm where
  op : Nat
  visible : Request → Bool

def Arm.matchesSite (a : Arm) (p : Request) := p.op == a.op && a.visible p

def suffix (r : Regions) (a : Arm) (qs : List Request) :=
  let starts := (qs.filter a.matchesSite).map Request.address
  qs.filter fun q => lookup r (q.prior a.op) [] starts q.address

/-- The nearest consumed handler is at the end of the list. Each
    subsequent capture requires a witness still present in that suffix. -/
inductive Present (r : Regions) (qs : List Request) : List Arm → Request → Prop
  | start (m : q ∈ qs) : Present r qs [] q
  | resume {a : Arm} (source : Present r qs rest p) (target : Present r qs rest q)
      (atSite : a.matchesSite p = true)
      (later : LaterAt r (q.prior a.op) [] p.address q.address) : Present r qs (a::rest) q

def remaining (r : Regions) (qs : List Request) : List Arm → List Request
  | [] => qs
  | a::rest => suffix r a (remaining r qs rest)

theorem exact (r : Regions) (qs : List Request) (arms : List Arm) (q : Request) :
    q ∈ remaining r qs arms ↔ Present r qs arms q := by
  induction arms generalizing q with
  | nil =>
    constructor
    · exact Present.start
    · rintro h
      cases h with | start m => exact m
  | cons a rest ih =>
    simp only [remaining,suffix,List.mem_filter,query,List.mem_map]
    constructor
    · rintro ⟨m,_,⟨p,⟨mp,h⟩,rfl⟩,s⟩
      exact .resume ((ih p).mp mp) ((ih q).mp m) h s
    · intro t
      cases t with
      | resume u v w s => exact ⟨(ih q).mpr v,_,⟨_,⟨(ih _).mpr u,w⟩,rfl⟩,s⟩

/-- If all possible order edges strictly increase a rank, each
    consumed handler removes at least the lowest remaining rank.
    No such premise is made for a loop or a recursive back edge. -/
theorem depth {r : Regions} {qs : List Request} {arms : List Arm} {q : Request}
    (rank : Request → Nat) (increases : ∀ a : Arm, ∀ p q : Request,
      a.matchesSite p = true → LaterAt r (q.prior a.op) [] p.address q.address →
      rank p < rank q)
    (m : q ∈ remaining r qs arms) : arms.length ≤ rank q := by
  have t := (exact r qs arms q).mp m
  clear m
  induction t with
  | start => simp
  | resume _ _ h e ih _ => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (increases _ _ _ h e))

/-- One descent. Each scan at a shared prefix can be used by all
    targets in the same region. This estimate needs no such sharing. -/
def measured (r : Regions) (leaf : Bool) : Address → List Address → Address → Bool × Nat
  | _,ss,[] => (leaf && ss.contains [],0)
  | a,ss,j::ys =>
    let s := scan (job (r a) ss) 0
    if s.seen.contains j then (true,s.pops)
    else
      let (answer,cost) := measured r leaf (j::a) (below j ss) ys
      (answer,s.pops+cost)

def edges (r : Regions) : Address → Address → Nat
  | _,[] => 0
  | a,j::ys => (r a).length + edges r (j::a) ys

theorem compile (r : Regions) (leaf : Bool) (a : Address) (ss : List Address) (t : Address) :
    let p := measured r leaf a ss t
    p.1 = lookup r leaf a ss t ∧ p.2 ≤ 2 * edges r a t := by
  induction t generalizing a ss with
  | nil => simp [measured,lookup,edges]
  | cons j ys ih =>
    have bound : (scan (job (r a) ss) 0).pops ≤ 2 * (r a).length := per_op _ _
    specialize ih (j::a) (below j ss)
    cases h : (scan (job (r a) ss) 0).seen.contains j <;>
      simp only [measured,lookup,edges,h,Bool.false_eq_true,ite_false,ite_true,
        Bool.false_or,Bool.true_or]
    · exact ⟨ih.1, by have := ih.2; omega⟩
    · exact ⟨trivial, by omega⟩

end Fresh.ScriptOrigin
