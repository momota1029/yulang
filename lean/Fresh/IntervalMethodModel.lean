import Fresh.IntervalMethodChoice

/-!
Connect positive lower bounds to all nominal models. When the calls
are unambiguous, even the intermediate propagation steps preserve each
model of the original bounds and the selected signatures.
-/
namespace Fresh.Interval.Method.Block
open Named (Term Value eval)
open Refine (I)

def Model (p : Block) (ρ : Named.Env) :=
  Center.Satisfies p.variance p.base ρ ∧
  (∀ i j, (i,j) ∈ p.copies → Center.Le p.variance (ρ j) (ρ i)) ∧
  ∀ s ∈ p.sites, ∀ m, p.Picks s m →
    Center.Le p.variance (ρ s.recv) (.app m.owner (eval ρ (p.payload m.target))) ∧
    Center.Le p.variance (ρ m.target) (ρ s.caller)

def problem (p : Block) (plan : Plan) :=
  p.initial ++ plan.flatMap fun (s,m) => p.obligations s m

variable {p : Block} {ρ : Named.Env} {s : Site} {m : Member}

theorem initial_exact (p : Block) (ρ) :
    Center.Satisfies p.variance p.initial ρ ↔
      Center.Satisfies p.variance p.base ρ ∧
      ∀ i j, (i,j) ∈ p.copies → Center.Le p.variance (ρ j) (ρ i) := by
  simp only [initial,Center.Satisfies,List.forall_mem_append,List.forall_mem_map]
  apply and_congr_right
  intro _
  exact ⟨fun h i j e => h (i,j) e,fun h ⟨i,j⟩ e => h i j e⟩

theorem obligations_exact (p : Block) (s m ρ) :
    Center.Satisfies p.variance (p.obligations s m) ρ ↔
      Center.Le p.variance (ρ s.recv) (.app m.owner (eval ρ (p.payload m.target))) ∧
      Center.Le p.variance (ρ m.target) (ρ s.caller) := by
  simp [obligations,Center.Satisfies,Center.Meaning,eval]

def Records (p : Block) (plan : Plan) :=
  ∀ s m, (s,m) ∈ plan ↔ s ∈ p.sites ∧ p.Picks s m

theorem problem_exact {plan} (rec : p.Records plan) (ρ) :
    Center.Satisfies p.variance (p.problem plan) ρ ↔ p.Model ρ := by
  have both : Center.Satisfies p.variance (p.problem plan) ρ ↔
      Center.Satisfies p.variance p.initial ρ ∧
      ∀ s m, (s,m) ∈ plan → Center.Satisfies p.variance (p.obligations s m) ρ := by
    simp only [problem,Center.Satisfies,List.forall_mem_append]
    apply and_congr_right
    intro _
    constructor
    · exact fun h s m e c mem => h c (List.mem_flatMap.mpr ⟨(s,m),e,mem⟩)
    · intro h c mem
      obtain ⟨⟨s,m⟩,e,t⟩ := List.mem_flatMap.mp mem
      exact h s m e c t
  rw [both,initial_exact]
  unfold Records at rec
  simp only [rec,obligations_exact,Model,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h x a y b => h x y ⟨a,b⟩,fun h x y m => h x m.1 y m.2⟩

private theorem lock {v : Rigid.Labels} {x y : Input} {k} (inv : v k = true)
    (sub : Rigid.Le v x (.field k y)) : x = .field k y := by
  have eq := (Rigid.align_le sub (by simp)).1
  cases x <;> simp [Small.head] at eq
  rename_i j a
  subst j
  rw [Rigid.field,ite_eq_left inv] at sub
  simp [sub.2]

private theorem emit_sound (ok : p.Ready) (valid : p.Model ρ) {g}
    (sub : g ⊆ p.discover) (sat : Center.Admits p.variance g ρ) :
    Center.Admits p.variance (p.emit g) ρ := by
  intro a b mem
  rcases List.mem_append.mp mem with e | e
  · obtain ⟨x,k,u,v,rfl,rfl,h,l,r⟩ := (agreements_exact _ _ _ _).mp e
    have fixed : Center.fixed p.variance k = true := decide_eq_true h
    have eq := (lock fixed (sat _ _ l)).symm.trans (lock fixed (sat _ _ r))
    rw [I.read,I.read,eq]
    exact Rigid.refl _ _
  · obtain ⟨site,ms,h⟩ := List.mem_flatMap.mp e
    obtain ⟨t,mt,h⟩ := List.mem_flatMap.mp h
    obtain ⟨decl,key,u,l⟩ := (possible_exact _ _ _ _).mp mt
    have pick := ok.chosen ms ⟨decl,key,(head_exact _ _ _).mp ⟨u,sub l⟩⟩
    have good := (obligations_exact p site t ρ).mpr (valid.2.2 _ ms _ pick)
    exact (Center.compile_exact _ _ _).mpr good a b h

private theorem run_sound (ok : p.Ready) (valid : p.Model ρ) {cs : Constraints}
    (sub : cs ⊆ p.discover) (sat : Center.Admits p.variance cs ρ) :
    Center.Admits p.variance (Policy.run p.rules cs) ρ := by
  have inc := Policy.least_sat p.closed.graph sub
  have h : Center.Admits p.variance (saturate cs) ρ := Rigid.closure sat
  rw [Policy.run]
  split
  · exact h
  · apply run_sound ok valid
    · have done := (Policy.fixed p.rules (cs := p.seed) (fun _ m => List.mem_append_left _ m)).2.2
      intro e m
      exact (List.mem_append.mp m).elim (fun l => done (p.emit_mono inc (List.mem_filter.mp l).1))
        (fun r => sub r)
    · intro x y m
      exact (List.mem_append.mp m).elim
        (fun l => emit_sound ok valid inc h _ _ (List.mem_filter.mp l).1) (sat x y)
termination_by (Rigid.remaining p.rules.pool cs).length
decreasing_by exact Rigid.decreases (by assumption)

theorem discovery_sound (ok : p.Ready) (valid : p.Model ρ) :
    Center.Admits p.variance p.discover ρ :=
  run_sound ok valid p.closed.source ((Center.compile_exact _ _ _).mpr
    ((initial_exact _ _).mpr ⟨valid.1,valid.2.1⟩))

theorem lower_sound (ok : p.Ready) (valid : p.Model ρ) {i k} (head : p.Head i k) :
    ρ i = .any ∨ ∃ a, ρ i = .app k a := by
  obtain ⟨a,e⟩ := head _ p.closed
  have sub := discovery_sound ok valid _ _ e
  rw [I.read,I.read,Function.comp_apply] at sub
  cases eq : ρ i with
  | var i => exact i.elim
  | any => exact .inl rfl
  | atom | app | arr =>
    rw [eq] at sub
    have hh := (Rigid.align_le sub (by simp [Center.encode,Named.encode])).1
    simp [Center.encode,Named.encode,Small.head] at hh
    all_goals subst_vars; exact .inr ⟨_,rfl⟩

/-- Every realization has the selected head, and any provider then
    visible on that head has exactly the recorded identity. -/
theorem fixed_member (ok : p.Ready) (valid : p.Model ρ) (mem : s ∈ p.sites)
    (pick : p.Picks s m) :
    (∃ a, ρ s.recv = .app m.owner a) ∧
    ∀ n ∈ p.members, n.owner = m.owner → n.key = s.key → n = m := by
  constructor
  · rcases lower_sound ok valid pick.1.2.2 with top | h
    · have bad := (valid.2.2 s mem m pick).1
      simp [top,Center.Le] at bad
    · exact h
  · rintro n decl owner key
    exact pick.2 _ ⟨decl,key,owner.symm ▸ pick.1.2.2⟩

end Fresh.Interval.Method.Block
