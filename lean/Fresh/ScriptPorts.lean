import Fresh.WeakCalls
import Fresh.EffectOrigin

/-! §5.1a. Dispatch joins every visible payload into the handler and
    distributes every reply to all corresponding continuations. Factoring
    each complete bipartite relation through one fresh position preserves
    the exact set of assignments at the original positions. -/
namespace Fresh.Interval.UnionFlow.Ports
open Components

variable {α : Type}

structure Channel where
  center : Nat
  sources : List Nat
  targets : List Nat
  deriving DecidableEq, Repr

def Channel.edges (c : Channel) : Components.Graph :=
  c.sources.map (·,c.center) ++ c.targets.map (c.center,·)

def generate (p : System α) (cs : List Channel) : System α :=
  {p with edges := p.edges ++ cs.flatMap Channel.edges}

def Uniform (cs : List Channel) (s : Env α) :=
  ∀ c ∈ cs, ∀ i ∈ c.sources, ∀ j ∈ c.targets, Sub (s i) (s j)

def Bounds (c : Channel) (s : Env α) :=
  (∀ i ∈ c.sources, Sub (s i) (s c.center)) ∧
  (∀ j ∈ c.targets, Sub (s c.center) (s j))

theorem generated (p : System α) (cs : List Channel) (s : Env α) :
    Models (generate p cs) s ↔ Models p s ∧ ∀ c ∈ cs, Bounds c s := by
  constructor
  · intro m
    refine ⟨⟨m.seed,fun e h => m.step e (List.mem_append_left _ h),m.cap⟩,?_⟩
    intro c h
    have edge : ∀ e ∈ c.edges, Sub (s e.1) (s e.2) := fun e mem =>
      m.step e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,h,mem⟩))
    exact ⟨fun i hi => edge (i,c.center) (List.mem_append_left _
        (List.mem_map.mpr ⟨i,hi,rfl⟩)),
      fun j hj => edge (c.center,j) (List.mem_append_right _
        (List.mem_map.mpr ⟨j,hj,rfl⟩))⟩
  · rintro ⟨m,all⟩
    refine ⟨m.seed,?_,m.cap⟩
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact m.step e old
    obtain ⟨c,h,k⟩ := List.mem_flatMap.mp new
    rcases List.mem_append.mp k with a|b
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      exact (all c h).1 i hi
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
      exact (all c h).2 j hj

def Original (cs : List Channel) (i : Nat) := ∀ c ∈ cs, i ≠ c.center

structure FreshFor (p : System α) (cs : List Channel) : Prop where
  seed : ∀ x ∈ p.seeds, Original cs x.1
  cap : ∀ x ∈ p.bans, Original cs x.1
  edge : ∀ e ∈ p.edges, Original cs e.1 ∧ Original cs e.2
  src : ∀ c ∈ cs, ∀ i ∈ c.sources, Original cs i
  dst : ∀ c ∈ cs, ∀ j ∈ c.targets, Original cs j
  unique : ∀ c ∈ cs, ∀ d ∈ cs, c.center = d.center → c = d

def extend (cs : List Channel) (s : Env α) : Env α := fun i a =>
  (Original cs i ∧ s i a) ∨ ∃ c ∈ cs, i = c.center ∧ ∃ j ∈ c.sources, s j a

theorem unchanged (cs : List Channel) (s : Env α) {i} (h : Original cs i) :
    extend cs s i = s i := by
  funext a
  exact propext ⟨fun m => m.elim And.right (fun ⟨c,b,e,_⟩ => False.elim (h c b e)),
    fun v => .inl ⟨h,v⟩⟩

variable {p : System α} {cs : List Channel} {s : Env α}

theorem expand (fresh : FreshFor p cs) (m : Models p s) (all : Uniform cs s) :
    Models (generate p cs) (extend cs s) := by
  rw [generated]
  constructor
  · constructor
    · intro x h; rw [unchanged cs s (fresh.seed x h)]; exact m.seed x h
    · intro e h
      rw [unchanged cs s (fresh.edge e h).1,unchanged cs s (fresh.edge e h).2]
      exact m.step e h
    · intro x h; rw [unchanged cs s (fresh.cap x h)]; exact m.cap x h
  intro c h
  constructor
  · intro i hi
    rw [unchanged cs s (fresh.src c h i hi)]
    exact fun a v => .inr ⟨c,h,rfl,i,hi,v⟩
  · intro j hj
    rw [unchanged cs s (fresh.dst c h j hj)]
    rintro a (⟨old,_⟩|⟨d,k,e,i,hi,v⟩)
    · exact False.elim (old c h rfl)
    · cases fresh.unique c h d k e
      exact all c h i hi j hj a v

theorem sound (m : Models (generate p cs) s) : Models p s ∧ Uniform cs s := by
  obtain ⟨old,all⟩ := (generated ..).mp m
  exact ⟨old,fun c h i hi j hj a v => (all c h).2 j hj a ((all c h).1 i hi a v)⟩

variable [DecidableEq α]

theorem complete (fresh : FreshFor p cs) :
    valid (generate p cs) = true ↔ ∃ s, Models p s ∧ Uniform cs s := by
  rw [accepted]
  exact ⟨fun ⟨s,h⟩ => ⟨s,sound h⟩,fun ⟨_,m,h⟩ => ⟨_,expand fresh m h⟩⟩

theorem principal (fresh : FreshFor p cs) {i j} (hi : Original cs i) (hj : Original cs j)
    (ok : valid (generate p cs)) (x y : Ty α) :
    (project (generate p cs) i j).Offers x y ↔
      ∃ s, Models p s ∧ Uniform cs s ∧ Sub x (s i) ∧ Sub (s j) y := by
  rw [UnionFlow.principal ok]
  constructor
  · rintro ⟨s,m,l,u⟩; exact ⟨s,(sound m).1,(sound m).2,l,u⟩
  · rintro ⟨s,m,h,l,u⟩
    exact ⟨_,expand fresh m h,by rwa [unchanged cs s hi],by rwa [unchanged cs s hj]⟩

def volume (cs : List Channel) :=
  (cs.map fun c => c.sources.length + c.targets.length).sum

omit [DecidableEq α] in
theorem size (p : System α) (cs : List Channel) :
    (generate p cs).edges.length = p.edges.length + volume cs := by
  simp only [generate,List.length_append,volume]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Channel.edges,ih,Nat.add_assoc]

theorem bound (p : System α) (cs : List Channel) (a : α) :
    let q := generate p cs
    (walk q.edges [] (sources q.seeds a)).pops +
      (walk (reverse q.edges) [] (sources q.bans a)).pops ≤
      p.seeds.length + p.bans.length + 2 * (p.edges.length + volume cs) := by
  let q := generate p cs
  have lo := linear q.edges (sources q.seeds a)
  have hi := linear (reverse q.edges) (sources q.bans a)
  have le (xs : List (Nat × α)) : (sources xs a).length ≤ xs.length := by
    simp only [sources,List.length_map]; exact List.length_filter_le ..
  have len : (reverse q.edges).length = q.edges.length := List.length_map _
  have l := le q.seeds
  have h := le q.bans
  change _ ≤ q.seeds.length + q.bans.length + 2 * (p.edges.length + volume cs)
  rw [← size p cs]
  unfold q at *
  omega

/-- Only the variable positions of a signature use these links.
    Hidden owners travel with the occurrence, not the operation. -/
structure Request where
  key : Effect.Key
  hidden : List Nat
  payload : Option Nat
  reply : Option Nat
  deriving Repr

structure Handler where
  owner : Nat
  key : Effect.Key
  input : Nat
  output : Nat
  receivers : List Nat
  answers : List Nat
  deriving Repr

def Visible (h : Handler) (q : Request) := q.key = h.key ∧ h.owner ∉ q.hidden

def visible (h : Handler) (qs : List Request) :=
  qs.filter fun q => decide (q.key = h.key ∧ h.owner ∉ q.hidden)

def channels (qs : List Request) (h : Handler) : List Channel :=
  let hits := visible h qs
  [⟨h.input,hits.filterMap Request.payload,h.receivers⟩,
   ⟨h.output,h.answers,hits.filterMap Request.reply⟩]

def plan (qs : List Request) (hs : List Handler) := hs.flatMap (channels qs)

def Receives (qs : List Request) (h : Handler) (s : Env α) (a : α) :=
  ∃ q ∈ qs, Visible h q ∧ ∃ i, q.payload = some i ∧ s i a

def Resumes (qs : List Request) (h : Handler) (s : Env α) (a : α) :=
  ∀ q ∈ qs, Visible h q → ∀ j, q.reply = some j → s j a

def Checks (qs : List Request) (hs : List Handler) (s : Env α) :=
  ∀ h ∈ hs, (∀ j ∈ h.receivers, Sub (Receives qs h s) (s j)) ∧
            (∀ i ∈ h.answers, Sub (s i) (Resumes qs h s))

omit [DecidableEq α] in
theorem dispatch (qs : List Request) (hs : List Handler) (s : Env α) :
    Uniform (plan qs hs) s ↔ Checks qs hs s := by
  have seen (h : Handler) (q : Request) :
      q ∈ visible h qs ↔ q ∈ qs ∧ Visible h q := by simp [visible,Visible]
  constructor
  · intro ok h m
    have hit := fun c (b : c ∈ channels qs h) => ok c (List.mem_flatMap.mpr ⟨h,m,b⟩)
    constructor
    · rintro j b a ⟨q,e,v,i,p,t⟩
      exact hit _ (.head _) i (List.mem_filterMap.mpr ⟨q,(seen h q).mpr ⟨e,v⟩,p⟩) j b a t
    · intro i b a t q e v j p
      exact hit _ (.tail _ (.head _)) i b j
        (List.mem_filterMap.mpr ⟨q,(seen h q).mpr ⟨e,v⟩,p⟩) a t
  · intro ok c mem i hi j hj a t
    obtain ⟨h,m,k⟩ := List.mem_flatMap.mp mem
    simp only [channels,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl
    · obtain ⟨q,e,p⟩ := List.mem_filterMap.mp hi
      obtain ⟨b,v⟩ := (seen h q).mp e
      exact (ok h m).1 j hj a ⟨q,b,v,i,p,t⟩
    · obtain ⟨q,e,p⟩ := List.mem_filterMap.mp hj
      obtain ⟨b,v⟩ := (seen h q).mp e
      exact (ok h m).2 i hi a t q b v j p

theorem infer (gs : WeakCalls.Groups) (qs : List Request) (hs : List Handler)
    (fresh : FreshFor (WeakCalls.attach p gs) (plan qs hs)) :
    valid (generate (WeakCalls.attach p gs) (plan qs hs)) = true ↔
      ∃ s, Models p s ∧ WeakCalls.Shared gs s ∧ Checks qs hs s := by
  simp only [complete fresh,WeakCalls.models,dispatch,and_assoc]

/-- Any permitted copy of a payload or answer preserves register
    membership. Uninitialized cells are represented by none. -/
def Typed (s : Env α) (r : Nat → Option α) :=
  ∀ i a, r i = some a → s i a

def copy (r : Nat → Option α) (i j : Nat) := fun k => if k = j then r i else r k

theorem transfer (ok : valid (generate p cs)) (c : Channel) (mem : c ∈ cs)
    (i j : Nat) (src : i ∈ c.sources) (dst : j ∈ c.targets) {r}
    (before : Typed (minimum (generate p cs)) r) :
    Typed (minimum (generate p cs)) (copy r i j) := by
  intro k a h
  by_cases eq : k = j
  · subst k
    exact (sound (model ok)).2 c mem i src j dst a (before i a (by simpa [copy] using h))
  · exact before k a (by simpa [copy,eq] using h)

end Fresh.Interval.UnionFlow.Ports
