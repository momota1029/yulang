import Goal.ArrowOrderExact
import Goal.AtomOrderExact

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AtomDomain

open AtomOrderExact

inductive Tree where
  | any
  | head (h : Head)
  | both (l r : Tree)

def Tree.demand : Tree → Demand
  | .any => .any
  | .head h => atom .demand h
  | .both l r => .inter l.demand r.demand

def Tree.heads : Tree → List Head
  | .any => []
  | .head h => [h]
  | .both l r => l.heads ++ r.heads

def read : {p : Polarity} → Ty Empty p → Option Tree
  | _,.any => some .any
  | _,.int => some (.head .int)
  | _,.bool => some (.head .bool)
  | _,.unit => some (.head .unit)
  | _,.nominal f => some (.head (.nominal f))
  | _,.inter p q => do
    let a ← read p
    let b ← read q
    some (.both a b)
  | _,_ => none
termination_by structural _ d => d

theorem read_type (d : Demand) : ∀ t, read d = some t → d = t.demand := by
  apply Ty.rec (motive_1 := fun p t =>
    match p with | .producer => True | .demand => ∀ a, read t = some a → t = a.demand)
    (motive_2 := fun _ _ => True) (t := d)
  all_goals try (intros; exact True.intro)
  case inter =>
    intro l r lh rh out found
    cases hl : read l <;> cases hr : read r <;> simp [read,hl,hr] at found
    subst out
    rw [Tree.demand,← lh _ hl,← rh _ hr]
  all_goals intro mode; cases mode <;> (intros; simp_all [read,Tree.demand,atom])

def headEq : Head → Head → Bool
  | .int,.int | .bool,.bool | .unit,.unit => true
  | .nominal a,.nominal b => a==b
  | _,_ => false

theorem headEq_exact (l r : Head) : headEq l r = true ↔ l=r := by
  cases l <;> cases r <;> simp [headEq]

def includes (heads : List Head) (h : Head) : Bool := heads.any (headEq h)

theorem includes_iff (heads : List Head) (h : Head) : includes heads h = true ↔ h ∈ heads := by
  simp only [includes,List.any_eq_true,headEq_exact]
  constructor
  · rintro ⟨there,seen,rfl⟩; exact seen
  · intro seen; exact ⟨h,seen,rfl⟩

/-- The left domain may be arbitrary. For a target made of head requirements,
complex shapes in the source fail a separating cast test. -/
def within (heads : List Head) : {p : Polarity} → Ty Empty p → Bool
  | _,.any => true
  | _,.int => includes heads .int
  | _,.bool => includes heads .bool
  | _,.unit => includes heads .unit
  | _,.nominal f => includes heads (.nominal f)
  | _,.inter l r => within heads l && within heads r
  | _,_ => false
termination_by structural _ d => d

private theorem atom_empty (h : Head) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k (atom .demand h) ↔ q=.trivial ∨ q=observes h := by
  cases h <;> cases k <;> cases q <;> simp [atom,observes,Probe.holdsAt,Probe.step,CastTable.empty,eq_comm]

theorem holds_iff (tree : Tree) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k tree.demand ↔ q=.trivial ∨ ∃ h ∈ tree.heads, q=observes h := by
  induction tree with
  | any =>
    cases k <;> cases q <;> simp [Tree.demand,Tree.heads,Probe.holdsAt,Probe.step]
  | head h => simp [Tree.demand,Tree.heads,atom_empty]
  | both l r hl hr =>
    rw [Tree.demand,Order.demand_inter_probes,hl,hr]
    simp only [Tree.heads,List.mem_append]
    constructor
    · rintro ((triv | ⟨h,mem,eq⟩) | (triv | ⟨h,mem,eq⟩))
      · exact .inl triv
      · exact .inr ⟨h,.inl mem,eq⟩
      · exact .inl triv
      · exact .inr ⟨h,.inr mem,eq⟩
    · rintro (triv | ⟨h,mem,eq⟩)
      · exact .inl (.inl triv)
      rcases mem with l | r
      · exact .inl (.inr ⟨h,l,eq⟩)
      · exact .inr (.inr ⟨h,r,eq⟩)

private theorem allowed_probes (heads : List Head) (s : Demand) (withinSet : within heads s = true) :
    ∀ k q, q.holdsAt CastTable.empty k s → q=.trivial ∨ ∃ h ∈ heads, q=observes h := by
  cases s with
  | param i => exact nomatch i
  | any =>
    intro k q known
    cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  | int =>
    intro k q known
    rcases (atom_empty .int k q).mp known with eq | eq
    · exact .inl eq
    · exact .inr ⟨.int,(includes_iff _ _).mp withinSet,eq⟩
  | bool =>
    intro k q known
    rcases (atom_empty .bool k q).mp known with eq | eq
    · exact .inl eq
    · exact .inr ⟨.bool,(includes_iff _ _).mp withinSet,eq⟩
  | unit =>
    intro k q known
    rcases (atom_empty .unit k q).mp known with eq | eq
    · exact .inl eq
    · exact .inr ⟨.unit,(includes_iff _ _).mp withinSet,eq⟩
  | nominal x =>
    intro k q known
    rcases (atom_empty (.nominal x) k q).mp known with eq | eq
    · exact .inl eq
    · exact .inr ⟨.nominal x,(includes_iff _ _).mp withinSet,eq⟩
  | inter l r =>
    intro k q known
    have next : within heads l = true ∧ within heads r = true := by simpa [within] using withinSet
    exact ((Order.demand_inter_probes _ _ _ _ _).mp known).elim
      (allowed_probes heads l next.1 k q) (allowed_probes heads r next.2 k q)
  | _ => simp [within] at withinSet
termination_by sizeOf s
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

def above : {p : Polarity} → Ty Empty p → Nat
  | _,.nominal f => f+1
  | _,.inter l r => max (above l) (above r)
  | _,_ => 0
termination_by structural _ d => d

def coloring (fresh : Nat) (heads : List Head) : CastTable :=
  fun origin target => origin = .nominal fresh ∧ target ∈ heads

abbrev ArgTest := {p : Polarity} → MonoTy → Ty Empty p → Prop

private def RedirectAt (fresh : Nat) (heads : List Head) (F : ArgTest) {p : Polarity}
    (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ h ∈ heads,
      Probe.step (coloring fresh heads) F t (.nominal fresh) →
      Probe.step (coloring fresh heads) F t (observes h)

private theorem step_redirect (fresh : Nat) (heads : List Head) (F : ArgTest)
    {p : Polarity} (t : Ty Empty p) : RedirectAt fresh heads F t := by
  apply Ty.rec (motive_1 := fun _ t => RedirectAt fresh heads F t)
    (motive_2 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case param => intro mode i; exact nomatch i
  case int => intro p; cases p <;> simp [RedirectAt,coloring,Probe.step]
  case bool => intro p; cases p <;> simp [RedirectAt,coloring,Probe.step]
  case unit => intro p; cases p <;> simp [RedirectAt,coloring,Probe.step]
  case any => intro p; cases p <;> simp [RedirectAt,Probe.step]
  case record => intro p f ih; cases p <;> simp [RedirectAt,Probe.step]
  case arrow => intro p d r ihD ihR; cases p <;> simp [RedirectAt,Probe.step]
  case never =>
    intro p
    cases p with
    | demand => exact True.intro
    | producer => intro h _ _; cases h <;> trivial
  case nominal =>
    intro p index
    cases p with
    | demand => exact True.intro
    | producer =>
      intro h mem recolored
      have disj : index=fresh ∨ index=fresh ∧ Head.nominal fresh ∈ heads := by
        simpa [Probe.step,coloring] using recolored
      have same : index=fresh := disj.elim id And.left
      subst index
      cases h <;> simp_all [observes,Probe.step,coloring]
  case union =>
    intro l r ihL ihR h mem joint
    have usable : Probe.step (coloring fresh heads) F l (.nominal fresh) ∧
        Probe.step (coloring fresh heads) F r (.nominal fresh) := joint
    have pl := ihL h mem usable.1
    have pr := ihR h mem usable.2
    cases h <;> exact ⟨pl,pr⟩

private theorem redirect (fresh : Nat) (heads : List Head) (v : MonoTy) (depth : Nat)
    (h : Head) (has : h∈heads)
    (passed : Probe.holdsAt (coloring fresh heads) depth v (.nominal fresh)) :
    Probe.holdsAt (coloring fresh heads) depth v (observes h) := by
  cases depth <;> exact step_redirect fresh heads _ v h has passed

private theorem realizes_target (tree : Tree) (fresh : Nat) :
    Accepts (coloring fresh tree.heads) (.arrow tree.demand .unit) (.arrow (.nominal fresh) .any) := by
  intro k q observed
  cases k with
  | zero =>
    cases q <;> try exact observed
    case call arg res => exact ⟨True.intro,FunctionOrder.acceptsAny _ _ 0 res observed.2⟩
  | succ d =>
    cases q <;> try exact observed
    case call arg res =>
      refine ⟨?_,FunctionOrder.acceptsAny _ _ (d+1) res observed.2⟩
      intro q source
      rcases (holds_iff tree d q).mp source with eq | ⟨h,member,equal⟩
      · subst q
        exact CastExtension.triv _ _ _
      · subst q
        have root : Probe.holdsAt (coloring fresh tree.heads) d arg (.nominal fresh) :=
          FunctionOrder.holds_from_empty _ _ _ _ (observed.1 (.nominal fresh) (by cases d <;> exact Or.inl rfl))
        exact redirect fresh tree.heads arg d h member root

private theorem bounded_input (heads : List Head) (s : Demand) (fresh : Nat) (far : above s ≤ fresh)
    (tested : ∀ q : Probe, q.holdsAt CastTable.empty 0 s →
      q.holdsAt (coloring fresh heads) 0 (.nominal fresh : MonoTy)) :
    within heads s = true := by
  cases s with
  | param i => exact nomatch i
  | any => rfl
  | int =>
    exact (includes_iff _ _).mpr (by simpa [Probe.holdsAt,Probe.step,coloring] using tested .int (Or.inl rfl))
  | bool =>
    exact (includes_iff _ _).mpr (by simpa [Probe.holdsAt,Probe.step,coloring] using tested .bool (Or.inl rfl))
  | unit =>
    exact (includes_iff _ _).mpr (by simpa [Probe.holdsAt,Probe.step,coloring] using tested .unit (Or.inl rfl))
  | nominal n =>
    have apart : fresh≠n := by simp only [above] at far; omega
    exact (includes_iff _ _).mpr (by simpa [Probe.holdsAt,Probe.step,coloring,apart] using tested (.nominal n) (Or.inl rfl))
  | never =>
    have notRecord := tested .records True.intro
    simp [Probe.holdsAt,Probe.step] at notRecord
  | record f =>
    have notRecord := tested .records True.intro
    simp [Probe.holdsAt,Probe.step] at notRecord
  | arrow d r =>
    have notCall := tested (.call .never .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 r⟩
    simp [Probe.holdsAt,Probe.step] at notCall
  | inter l r =>
    have left : above l≤fresh := Nat.le_trans (Nat.le_max_left _ _) (by simpa [above] using far)
    have right : above r≤fresh := Nat.le_trans (Nat.le_max_right _ _) (by simpa [above] using far)
    rw [within,Bool.and_eq_true]
    exact ⟨
      bounded_input heads l fresh left (fun q has =>
        tested q ((Order.demand_inter_probes _ _ _ _ _).mpr (.inl has))),
      bounded_input heads r fresh right (fun q has =>
        tested q ((Order.demand_inter_probes _ _ _ _ _).mpr (.inr has)))⟩
termination_by sizeOf s
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

/-- Exact finite domain comparison when the target requirement is a
conjunction of rigid atomic heads. The separating cast starts from a
fresh nominal head: no empty-table collapse of distinct heads is used. -/
theorem exact (source : Demand) (target : Tree) :
    ArrowOrderExact.DomainOrder source target.demand ↔ within target.heads source = true := by
  constructor
  · intro order
    let fresh := above source
    have pass := order (coloring fresh target.heads) (.nominal fresh) (realizes_target target fresh)
    have callOk := pass 1 (.call (.nominal fresh) .trivial)
      ⟨fun _ h => h,True.intro⟩
    exact bounded_input target.heads source fresh (Nat.le_refl _) callOk.1
  · intro yes
    have sub : Subtype (.arrow source .unit) (.arrow target.demand .unit) := by
      apply FunctionOrder.arrow_domain
      intro k q held
      exact (holds_iff target k q).mpr (allowed_probes target.heads source yes k q held)
    exact fun casts required got => sub casts _ got

end Yulang.Goal.AtomDomain
