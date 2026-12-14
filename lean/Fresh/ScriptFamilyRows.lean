import Fresh.ScriptPorts

/-! §5.1a–b. For each (parent, operation), use the row edges left
    after subtraction and bypass of protected requests. Value edges
    travel in opposite directions for the two ends of each operation.
    Retain their dependencies when a definition is opened elsewhere. -/
namespace Fresh.Interval.UnionFlow.FamilyRows
open Components

structure Site where
  row : Nat
  payload : Option Nat
  reply : Option Nat
  deriving Repr

structure Lane where
  rows : Components.Graph
  sends : List Site
  arms : List Site
  deriving Repr

def wire (i j : Option Nat) : Components.Graph :=
  match i, j with
  | some a, some b => [(a,b)]
  | _, _ => []

def links (l : Lane) : Components.Graph := l.sends.flatMap fun q =>
  let seen := reach l.rows [q.row]
  l.arms.flatMap fun h =>
    if h.row ∈ seen then wire q.payload h.payload ++ wire h.reply q.reply else []

variable {α : Type}

def Flows (g : Components.Graph) (s : Env α) := ∀ e ∈ g, Sub (s e.1) (s e.2)

def Pass (s : Env α) (i j : Option Nat) :=
  ∀ a b, i = some a → j = some b → Sub (s a) (s b)

def Checks (l : Lane) (s : Env α) :=
  ∀ q ∈ l.sends, ∀ h ∈ l.arms, Components.Path l.rows q.row h.row →
    Pass s q.payload h.payload ∧ Pass s h.reply q.reply

theorem wiring (s : Env α) (i j : Option Nat) : Flows (wire i j) s ↔ Pass s i j := by
  cases i <;> cases j <;> simp [Flows,wire,Pass]

theorem dispatch (l : Lane) (s : Env α) : Flows (links l) s ↔ Checks l s := by
  have eq (q h : Site) : h.row ∈ reach l.rows [q.row] ↔ Components.Path l.rows q.row h.row := by
    simp [path]
  constructor
  · intro ok q mq h mh vis
    have push : Flows (wire q.payload h.payload ++ wire h.reply q.reply) s := by
      intro e m
      apply ok e
      apply List.mem_flatMap.mpr
      refine ⟨q,mq,List.mem_flatMap.mpr ⟨h,mh,?_⟩⟩
      simpa only [ite_eq_left ((eq q h).mpr vis)] using m
    rw [← wiring,← wiring]
    exact ⟨fun e m => push e (List.mem_append_left _ m),
      fun e m => push e (List.mem_append_right _ m)⟩
  · intro ok e mem
    obtain ⟨q,mq,b⟩ := List.mem_flatMap.mp mem
    obtain ⟨h,mh,v⟩ := List.mem_flatMap.mp b
    split at v
    · rename_i hit
      obtain ⟨a,b⟩ := ok q mq h mh ((eq q h).mp hit)
      rw [← wiring] at a b
      exact (List.mem_append.mp v).elim (a e) (b e)
    · contradiction

def connect (p : System α) (ls : List Lane) :=
  {p with edges := p.edges ++ ls.flatMap links}

theorem linked (p : System α) (ls : List Lane) (s : Env α) :
    Models (connect p ls) s ↔ Models p s ∧ ∀ l ∈ ls, Checks l s := by
  constructor
  · intro m
    exact ⟨⟨m.seed,fun e h => m.step e (List.mem_append_left _ h),m.cap⟩,
      fun l ml => (dispatch l s).mp fun e b =>
        m.step e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,ml,b⟩))⟩
  · rintro ⟨m,h⟩
    refine ⟨m.seed,fun e b => ?_,m.cap⟩
    rcases List.mem_append.mp b with old|extra
    · exact m.step e old
    · obtain ⟨l,ml,v⟩ := List.mem_flatMap.mp extra
      exact (dispatch l s).mpr (h l ml) e v

/-- All occurrences of this public signature share the same interface
    within one instance. Private vertices, including recursive cycles,
    can be eliminated. -/
def Interface (p : System α) (roots : List Nat) (s : Env α) :=
  (∀ i ∈ roots, ∀ j ∈ roots, Components.Path p.edges i j → Sub (s i) (s j)) ∧
  (∀ i ∈ roots, ∀ v ∈ p.seeds, Components.Path p.edges v.1 i → s i v.2) ∧
  (∀ i ∈ roots, ∀ v ∈ p.bans, Components.Path p.edges i v.1 → ¬s i v.2)

theorem reopen (p : System α) (roots : List Nat) (s : Env α) (ok : ∃ t, Models p t) :
    Interface p roots s ↔ ∃ t, Models p t ∧ ∀ i ∈ roots, t i = s i := by
  constructor
  · obtain ⟨old,m⟩ := ok
    rintro ⟨order,seed,cap⟩
    let t := fun j x =>
      (∃ v ∈ p.seeds, Components.Path p.edges v.1 j ∧ v.2 = x) ∨
      ∃ i ∈ roots, Components.Path p.edges i j ∧ s i x
    refine ⟨t,⟨fun v b => .inl ⟨v,b,.refl,rfl⟩,?_,?_⟩,?_⟩
    · rintro e b x (⟨v,mv,h,rfl⟩|⟨i,mi,h,val⟩)
      · exact .inl ⟨v,mv,h.next b,rfl⟩
      · exact .inr ⟨i,mi,h.next b,val⟩
    · rintro v b (⟨w,mw,h,eq⟩|⟨i,mi,h,val⟩)
      · exact m.cap v b (eq ▸ m.push h _ (m.seed w mw))
      · exact cap i mi v b h val
    · intro j mj
      funext x
      apply propext
      refine ⟨?_,fun v => .inr ⟨j,mj,.refl,v⟩⟩
      rintro (⟨v,mv,h,rfl⟩|⟨i,mi,h,val⟩)
      · exact seed j mj v mv h
      · exact order i mi j mj h _ val
  · rintro ⟨t,m,eq⟩
    constructor
    · intro i mi j mj h
      rw [← eq i mi,← eq j mj]
      exact m.push h
    · exact ⟨fun i b v mv h => eq i b ▸ m.push h _ (m.seed v mv),
        fun i b v mv h x => m.cap v mv (m.push h _ ((eq i b).symm ▸ x))⟩

theorem principal [DecidableEq α] (p : System α) (ls : List Lane)
    (roots : List Nat) (s : Env α) :
    (valid (connect p ls) = true ∧ Interface (connect p ls) roots s) ↔
    ∃ t, Models p t ∧ (∀ l ∈ ls, Checks l t) ∧ ∀ i ∈ roots, t i = s i := by
  rw [accepted]
  constructor
  · rintro ⟨ok,h⟩
    obtain ⟨t,m,e⟩ := (reopen _ _ _ ok).mp h
    exact ⟨t,((linked ..).mp m).1,((linked ..).mp m).2,e⟩
  · rintro ⟨t,m,h,e⟩
    have ok := (linked ..).mpr ⟨m,h⟩
    exact ⟨⟨t,ok⟩,(reopen _ _ _ ⟨t,ok⟩).mpr ⟨t,ok,e⟩⟩

/-! A seedless two-input component. The first input is the initial
    state, the second the value written by the action. An arm may
    resume several times with the old or new state. -/
namespace State

structure Report where
  base : Components.Graph
  lanes : List Lane
  edges : Components.Graph
  initial : Nat
  written : Nat
  result : Nat
  published : List Nat

def agrees {β : Type} [DecidableEq β] (xs ys : List β) :=
  xs.all (fun i => decide (i ∈ ys)) && ys.all (fun i => decide (i ∈ xs))

theorem same {β : Type} [DecidableEq β] (xs ys : List β) :
    agrees xs ys = true ↔ ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨l,r⟩ i => ⟨l i,r i⟩,fun h => ⟨fun i => (h i).mp,fun i => (h i).mpr⟩⟩

variable (r : Report)

def check :=
  agrees (r.lanes.flatMap links) r.edges &&
  agrees r.published ([r.initial,r.written].filter fun i =>
    decide (r.result ∈ reach (r.base ++ r.edges) [i]))

def Admits (inputs : Env α) (output : Ty α) :=
  ∃ t, Flows r.base t ∧ (∀ l ∈ r.lanes, Checks l t) ∧
    (∀ i ∈ [r.initial,r.written], Sub (inputs i) (t i)) ∧ Sub (t r.result) output

theorem scheme (ok : check r = true) (inputs : Env α) (output : Ty α) :
    (∀ i ∈ r.published, Sub (inputs i) output) ↔ Admits r inputs output := by
  simp only [check,Bool.and_eq_true,same] at ok
  let p : System α := { edges := r.base ++ r.edges }
  have model (t : Env α) : Models p t ↔ Flows r.base t ∧ ∀ l ∈ r.lanes, Checks l t := by
    have eq (e) : e ∈ p.edges ↔ e ∈ (connect ({edges := r.base} : System α) r.lanes).edges := by
      simp only [p,connect,List.mem_append,ok.1]
    have iff : Models p t ↔ Models (connect ({edges := r.base} : System α) r.lanes) t :=
      ⟨fun h => ⟨h.seed,fun e m => h.step e ((eq e).mpr m),h.cap⟩,
       fun h => ⟨h.seed,fun e m => h.step e ((eq e).mp m),h.cap⟩⟩
    rw [iff,linked]
    exact and_congr_left' ⟨fun h => h.step,fun h => ⟨(fun _ m => nomatch m),h,(fun _ m => nomatch m)⟩⟩
  have pub (i) : i ∈ r.published ↔ i ∈ [r.initial,r.written] ∧
      Components.Path p.edges i r.result := by
    rw [ok.2]
    simp only [List.mem_filter,decide_eq_true_eq,path,List.mem_singleton,exists_eq_left,p]
  constructor
  · intro bound
    let t := fun j x => ∃ i ∈ [r.initial,r.written], Components.Path p.edges i j ∧ inputs i x
    have m : Models p t := by
      refine ⟨(fun _ h => nomatch h),?_,(fun _ h => nomatch h)⟩
      rintro e b x ⟨i,mi,h,v⟩
      exact ⟨i,mi,h.next b,v⟩
    obtain ⟨l,h⟩ := (model t).mp m
    refine ⟨t,l,h,fun i b _ v => ⟨i,b,.refl,v⟩,?_⟩
    rintro x ⟨i,b,step,v⟩
    exact bound i ((pub i).mpr ⟨b,step⟩) x v
  · rintro ⟨t,l,h,lo,upper⟩ i b x v
    obtain ⟨m,step⟩ := (pub i).mp b
    exact upper x (((model t).mpr ⟨l,h⟩).push step x (lo i m x v))

def run (shots : List Bool) (initial written : α) : Nat → List α
  | 0 => [initial]
  | n+1 => shots.flatMap fun replace => run shots (if replace then written else initial) written n

theorem execution (ok : check r = true) (shots : List Bool) (n : Nat)
    (start : r.initial ∈ r.published)
    (update : n ≠ 0 → true ∈ shots → r.written ∈ r.published)
    (inputs : Env α) (output : Ty α)
    (admits : Admits r inputs output) {a b : α}
    (ha : inputs r.initial a) (hb : inputs r.written b) :
    ∀ x ∈ run shots a b n, output x := by
  have bounds := (scheme r ok inputs output).mpr admits
  have go (m : Nat) (small : m ≤ n) (v : α) (hv : output v) :
      ∀ x ∈ run shots v b m, output x := by
    induction m generalizing v with
    | zero => simpa [run] using hv
    | succ m ih =>
      intro x h
      obtain ⟨replace,member,mx⟩ := List.mem_flatMap.mp h
      apply ih (by omega) _ _ x mx
      split
      · rename_i new
        exact bounds _ (update (by omega) (new ▸ member)) _ hb
      · exact hv
  exact go n (by omega) a (bounds _ start _ ha)

end State
end Fresh.Interval.UnionFlow.FamilyRows
