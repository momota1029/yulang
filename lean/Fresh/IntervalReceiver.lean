import Fresh.IntervalCacheReady

/-!
Probe a receiver by putting its type in the leading slot of the
caller's constraints. Recursive calls use their shared arrow. An
external call contributes only when its provider can be generalized.
Every such occurrence introduces private variables via demand.
-/
namespace Fresh.Interval.Scc.Program
open Named (Value eval)
open LetPoly (Formula Offers)
open Method (Block Member)

def visible (p : Program) (todo : List Dot) (i : Nat) :=
  p.calls.filter fun c => decide (c.caller ∈ p.members i) &&
    (decide (c.target ∈ p.members i) || p.safe todo c.target)

def view (p : Program) (todo : List Dot) (a : Cache) (i : Nat) :=
  let ids := p.members i
  (Formula.free (ids.flatMap p.bounds)).both
    (conjoin ((p.visible todo i).map (p.call ids a)))

def receiver (p : Program) (todo : List Dot) (a : Cache) (d : Dot) :=
  let t := LetPoly.rename Nat.succ d.receiver
  (Formula.free [.within 0 [t] [t]]).both ((p.view todo a d.site.caller).pull Nat.succ)

def Preview (p : Program) (todo : List Dot) (i : Nat) (σ : Named.Env) :=
  (∀ j, p.Inside i j → Center.Satisfies p.variance (p.bounds j) σ) ∧
  ∀ c ∈ p.calls, p.Inside i c.caller → (p.Inside i c.target ∨ p.Safe todo c.target) →
    p.Accepts i p.Instance σ c

variable {p : Program} {todo : List Dot} {a b : Cache}

theorem visible_exact (p : Program) (todo i c) :
    c ∈ p.visible todo i ↔ c ∈ p.calls ∧ p.Inside i c.caller ∧
      (p.Inside i c.target ∨ p.Safe todo c.target) := by
  simp [visible,members_exact,safe_exact]

theorem Ready.same_view (ok : p.Closed) (ha : p.Ready todo a) (hb : p.Ready todo b) (i) :
    p.view todo a i = p.view todo b i := by
  unfold view
  dsimp only
  congr 2
  apply List.map_congr_left
  intro c mem
  obtain ⟨e,_,dst⟩ := (visible_exact _ _ _ _).mp mem
  by_cases localCall : c.target ∈ p.members i
  · simp only [call,localCall,↓reduceIte]
  · have s := dst.resolve_left (mt (members_exact _ _ _).mpr localCall)
    have dec := (ok c e).2
    have same := ha.built.unique hb.built (ha.full _ dec s) (hb.full _ dec s)
    simp only [call,localCall,↓reduceIte,read,same]

theorem Ready.call (ok : p.Closed) (h : p.Ready todo a)
    {c i} (mem : c ∈ p.visible todo i) (σ) :
    (p.call (p.members i) a c).Sat p.variance σ ↔ p.Accepts i p.Instance σ c := by
  obtain ⟨e,_,dst⟩ := (visible_exact _ _ _ _).mp mem
  unfold Program.call Accepts
  rw [← members_exact]
  by_cases localCall : c.target ∈ p.members i
  · simp [localCall,Formula.free_exact,Center.Satisfies,Center.Meaning]
  · have s := dst.resolve_left (mt (members_exact _ _ _).mpr localCall)
    have known := h.full _ (ok c e).2 s
    have exactUse := exact_instance (h.built.exact ok known) σ
    simp only [localCall,↓reduceIte,demand_exact,exactUse,
      false_and,false_or,not_false_eq_true,true_and]

theorem view_exact (ok : p.Closed) (h : p.Ready todo a) (i σ) :
    (p.view todo a i).Sat p.variance σ ↔ p.Preview todo i σ := by
  simp only [view,Formula.both_exact,Formula.free_exact,Center.Satisfies,List.forall_mem_flatMap,
    conjoin_exact,List.forall_mem_map,Preview,members_exact]
  apply and_congr_right
  intro _
  constructor
  · intro calls c mem src dst
    have seen := (visible_exact _ _ _ _).mpr ⟨mem,src,dst⟩
    exact (h.call ok seen σ).mp (calls c seen)
  · intro calls c mem
    obtain ⟨e,src,dst⟩ := (visible_exact _ _ _ _).mp mem
    exact (h.call ok mem σ).mpr (calls c e src dst)

theorem receiver_exact (ok : p.Closed) (h : p.Ready todo a) (d σ t) :
    Offers (p.receiver todo a d) p.variance σ t ↔
      t = eval σ d.receiver ∧ p.Preview todo d.site.caller σ := by
  simp only [Offers,receiver,Formula.both_exact,Formula.free_exact,Formula.pull_exact,
    Center.Satisfies,List.forall_mem_singleton,Center.Meaning,Center.point,
    LetPoly.rename_exact,view_exact ok h]
  rfl

def probe (p : Program) (todo : List Dot) (a : Cache) (d : Dot) (ms : List Member) : Block :=
  ⟨p.variance,(p.receiver todo a d).clauses,[],[],ms,fun _ => .any⟩

/-- No arbitrary solution chosen by the solver serves as a lower bound.
    A discovered head restricts every witness, allowing widening to any. -/
theorem head_sound (ok : p.Closed) (h : p.Ready todo a) {d ms k σ}
    (head : (p.probe todo a d ms).Head 0 k)
    (valid : p.Preview todo d.site.caller σ) :
    eval σ d.receiver = .any ∨ ∃ x, eval σ d.receiver = .app k x := by
  obtain ⟨τ,sat⟩ := (receiver_exact ok h d σ _).mpr ⟨rfl,valid⟩
  let b := p.probe todo a d ms
  have ready : b.Ready := fun _ e => by cases e
  have model : b.Model (LetPoly.weave (LetPoly.push (eval σ d.receiver) σ) τ) :=
    ⟨sat,by simp [b,probe]⟩
  exact Method.Block.lower_sound ready model head

end Fresh.Interval.Scc.Program
