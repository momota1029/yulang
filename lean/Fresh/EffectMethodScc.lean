import Fresh.EffectMethodGround

/-! An effect-tier dot denotes two unary calls. All producer calls
    already exist during lookup. Only committed declarations add
    constraints and participate in the final SCC partition. -/
namespace Fresh.Effect.Dot.Feedback
open Block (Member)
open Interval.Scc (Call Program Cache Known fetch Requests Exports)

def produce (w : Watch) : Call := ⟨w.caller,w.producer,w.arg,.var w.slot⟩

def invoke (p : Pick) : Call :=
  ⟨p.1.caller,p.2.2,.var p.1.slot,.var p.1.caller⟩

def stage (base : Program) (ws : List Watch) (ps : List Pick) :=
  (base.extend (ws.map produce)).extend (ps.map invoke)

variable {ds : List Member} {ws : List Watch} {r : Result}
  {base : Program} {cache : Cache} {i : Nat}

/-- From any intermediate round, a saved scheme outside the pending
    callers remains canonical after all subsequent method edges. -/
theorem Resolves.unchanged (h : Resolves ds ws r) (built : base.Built cache)
    (pending : ∀ w ∈ ws, ¬ Known cache w.caller) (hit : Known cache i)
    (closed : (base.extend (r.plan.map invoke)).Closed) :
    (base.extend (r.plan.map invoke)).members i = base.members i ∧
    fetch cache i = fetch (base.extend (r.plan.map invoke)).schedule i := by
  have fresh : Program.FreshCalls cache (r.plan.map invoke) := by
    intro c m
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
    exact pending p.1 (h.sites.mem_iff.mp (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)))
  exact ⟨built.members_fixed hit fresh,(built.extend fresh).canonical closed hit⟩

/-- Only the effect-call fragment is discharged here. An outstanding
    role or field is returned by run and needs its own typing rule. -/
def publish (base : Program) (ds : List Member) (ws : List Watch) : Option (List Pick × Exports) :=
  let r := run ds ws
  if r.rest.isEmpty && Block.validate (rows ds r.plan) then
    (stage base ws r.plan).infer.map (r.plan,·)
  else none

def Admits (ds : List Member) (ws : List Watch) (ps : List Pick) :=
  (∃ n, Resolves ds ws ⟨ps,[],n⟩) ∧ Block.Valid (rows ds ps)

theorem publish_exact (base ds ws ps x) :
    publish base ds ws = some (ps,x) ↔
      Admits ds ws ps ∧ (stage base ws ps).infer = some x := by
  simp only [publish,Admits,← run_exact]
  cases run ds ws with
  | mk picks rest rounds =>
    cases rest with
    | cons => simp
    | nil =>
      simp [Block.validate_exact]
      constructor
      · rintro ⟨ok,h,rfl⟩; exact ⟨⟨rfl,ok⟩,h⟩
      · rintro ⟨⟨rfl,ok⟩,h⟩; exact ⟨ok,h,rfl⟩

def Meets (base : Program) (ds : List Member) (ws : List Watch) (qs : Requests) (ρ : Interval.Named.Env) :=
  ∃ ps, Admits ds ws ps ∧ (stage base ws ps).Meets qs ρ

theorem principal (base ds ws qs ρ) :
    (∃ ps x, publish base ds ws = some (ps,x) ∧ (x.query qs).Sat x.variance ρ) ↔
      Meets base ds ws qs ρ := by
  simp only [publish_exact,Meets,← Program.principal,and_assoc,exists_and_left]

def solve (base : Program) (ds : List Member) (ws : List Watch) (qs : Requests) :=
  (publish base ds ws).bind fun out => out.2.solve qs

theorem solve_sound {qs ρ} (ok : solve base ds ws qs = some ρ) :
    Meets base ds ws qs ρ := by
  obtain ⟨⟨ps,x⟩,out,sol⟩ := Option.bind_eq_some_iff.mp ok
  exact (principal ..).mp ⟨ps,x,out,Exports.sound sol⟩

theorem solve_exact (base ds ws qs) :
    (∃ ρ, solve base ds ws qs = some ρ) ↔ ∃ ρ, Meets base ds ws qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,solve_sound h⟩
  · rintro ⟨ρ,m⟩
    obtain ⟨ps,x,pub,sat⟩ := (principal ..).mpr m
    rw [solve,pub,Option.bind_some]
    exact (Exports.solve_exact _ _).mpr ⟨_,sat⟩

end Fresh.Effect.Dot.Feedback
