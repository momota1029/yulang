import Fresh.EffectReply

/-! Type preservation and reflection for the resolved arm calculus.
    The bit test here is the branch after condition elaboration. Its
    hidden match binder cannot affect user variables or k's summary. -/
namespace Fresh.Effect.Branch.Reply
variable {n : Nat}

def arm (flag : Bool) (b : Term n) : Arm n := ⟨.bit flag,b.compile,none⟩

theorem arm_iff (Γ : Ctx n) (d flag b s) :
    (arm flag b).Typing Γ d s ↔
      b.Typing (Γ.put ((Pat.bit flag).bindings d)) s := by
  have good : ∀ x ∈ widen (.bit true), x ∈ booleans := fun _ h => h
  simp only [Term.Typing,Arm.Typing,arm,Arm.context,Arm.test,Option.getD_none,
    Code.lit]
  constructor
  · rintro ⟨_,_,rfl,_,ok,rfl⟩
    exact ok
  · exact fun h => ⟨_,s,rfl,good,h,rfl⟩

theorem exhaustive (d) (a b : Term n) :
    Cases.rest (.start d) (arms a b).compile = [] ↔ ∀ p ∈ d, p ∈ booleans := by
  rw [Cases.coverage]
  constructor
  · intro h p mem
    obtain ⟨u,m,_,x,pick⟩ := h (inhabit p) (by rw [realized]; exact mem)
    simp only [arms,ValueArms.compile,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> cases p <;> first | exact bit_mem _ | contradiction
  · intro h x mem
    have bit := h _ mem
    cases x with
    | bit f =>
      cases f
      · exact ⟨arm false b,.tail _ (.head _),rfl,_,rfl⟩
      · exact ⟨arm true a,.head _,rfl,_,rfl⟩
    | _ => simp [booleans,point] at bit

theorem arms_iff (Γ : Ctx n) (d) {a b : Term n} {A B : Summary n → Prop}
    (left : ∀ xs s, a.Typing (Γ.put xs) s ↔ A s)
    (right : ∀ xs s, b.Typing (Γ.put xs) s ↔ B s) (s) :
    Cases.Typing Γ (.start d) (arms a b).compile s ↔
      (∀ p ∈ d, p ∈ booleans) ∧ ∃ u v, A u ∧ B v ∧ u.merge v = s := by
  change Cases.Typing Γ _ [arm true a,arm false b] _ ↔ _
  constructor
  · intro as
    have total := (exhaustive d a b).mp as.complete
    cases as with
    | cons p rest =>
      cases rest with
      | cons q last =>
        cases last
        refine ⟨total,_,_,(left _ _).mp ((arm_iff ..).mp p),(right _ _).mp ((arm_iff ..).mp q),?_⟩
        simp [Summary.merge,Summary.empty]
  · rintro ⟨total,u,v,p,q,rfl⟩
    have eq : v = v.merge .empty := by simp [Summary.merge,Summary.empty]
    rw [eq]
    exact .cons ((arm_iff ..).mpr ((left ..).mpr p))
      (.cons ((arm_iff ..).mpr ((right ..).mpr q)) (.nil ((exhaustive d a b).mpr total)))


theorem typing (e : Reply n) {ρ} {Γ Δ : Ctx n} (env : Aligned ρ Γ.vars Δ.vars)
    (ks : Δ.cont = Γ.cont) (s) : (lower ρ e).Typing Δ s ↔ Typing Γ e s := by
  induction e generalizing ρ Γ Δ s with
  | lit | send => rfl
  | var i => simp only [Typing,lower,Term.Typing,Term.compile,Code.var,env i]
  | resume i => simp only [Typing,lower,Term.Typing,Term.compile,Code.resume,ks]
  | zero a ih =>
    rw [Typing,lower,Term.Typing,Term.compile]
    exact exists_congr fun u => and_congr_left' (ih env ks u)
  | bind a b ia ib =>
    rw [Typing,lower,Term.Typing,Term.compile]
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ia env ks u) (and_congr_left'
        (ib (Γ := Γ.put u.vals) (Δ := Δ.put u.vals) (env.lift _) ks v))
  | apply a ih =>
    simp only [Typing,lower,Term.Typing,Term.compile,Code.bind,Code.resumeVar,Ctx.put,
      List.getElem?_cons_zero,Option.some.injEq,exists_eq_left',ks,and_assoc]
    exact exists_congr fun u => exists_congr fun _ => and_congr_left' (ih env ks u)
  | test c a b ic ia ib =>
    rw [Typing,lower,Term.Typing,Term.compile]
    have both (d s) := arms_iff Δ d (a := lower (skip ρ) a) (b := lower (skip ρ) b)
      (A := Typing Γ a) (B := Typing Γ b)
      (fun xs => ia (Δ := Δ.put xs) (env.skip xs) ks)
      (fun xs => ib (Δ := Δ.put xs) (env.skip xs) ks) s
    change (∃ t u, (lower ρ c).Typing Δ t ∧ Cases.Typing Δ (.start t.vals)
      (arms (lower (skip ρ) a) (lower (skip ρ) b)).compile u ∧ t.keep u = s) ↔ _
    simp only [ic env ks,both]
    constructor
    · rintro ⟨t,_,ct,⟨ok,u,v,l,r,rfl⟩,eq⟩
      exact ⟨t,u,v,ct,ok,l,r,eq⟩
    · rintro ⟨t,u,v,ct,ok,l,r,eq⟩
      exact ⟨t,_,ct,⟨ok,u,v,l,r,rfl⟩,eq⟩

theorem exact (e : Reply n) (Γ s) : (lower id e).infer Γ = some s ↔ Typing Γ e s :=
  (Term.exact ..).trans (typing e (fun _ => rfl) rfl s)

theorem safe (e : Reply n) {Γ s σ} (ok : Typing Γ e s) (env : Valid Γ σ) :
    s.OK (run σ e) := by
  rw [← evaluation e (ρ := id) (τ := σ) (fun _ => rfl) rfl]
  exact Term.safety _ ((typing e (fun _ => rfl) rfl _).mpr ok) env


def nodes : Reply n → Nat
  | .bind a b => 1 + nodes a + nodes b
  | .test c a b => 1 + nodes c + nodes a + nodes b
  | .zero a | .apply a => 1 + nodes a
  | _ => 1

open Fresh.Interval.UnionFlow.Action (instructions emitted_nodes values) in
theorem size (e : Reply n) (ρ) :
    instructions (Machine.emit (lower ρ e)) ≤ 3 * nodes e := by
  rw [emitted_nodes]
  induction e generalizing ρ with
  | bind a b ia ib =>
    have := ia ρ
    have := ib (lift ρ)
    simp only [lower,nodes,Fresh.Interval.UnionFlow.Action.nodes]
    omega
  | test c a b ic ia ib =>
    have := ic ρ
    have := ia (skip ρ)
    have := ib (skip ρ)
    simp only [lower,nodes,arms,Fresh.Interval.UnionFlow.Action.nodes,values,
      Fresh.Interval.UnionFlow.Action.test]
    omega
  | zero a ih | apply a ih =>
    have := ih ρ
    simp only [lower,nodes,Fresh.Interval.UnionFlow.Action.nodes]
    omega
  | _ => simp [lower,nodes,Fresh.Interval.UnionFlow.Action.nodes]

theorem executes (e : Reply n) {locals σ} (matchEnv : Machine.Aligned locals σ) :
    Machine.Executes (.eval (Machine.emit (lower id e)) locals,[]) (run σ e) := by
  rw [← evaluation e (ρ := id) (τ := σ) (fun _ => rfl) rfl]
  exact Machine.emit_exact _ matchEnv

theorem shallow (e : Reply n) (z : Zone n) (allow key tail vals σ x k) :
    let h : Handler n := ⟨z,allow,⟨key,none,(lower id e).compile,none⟩ :: tail,vals⟩
    h.run σ (.ask (origin z key) x k) = run ((σ.push k).put (payload x)) e := by
  dsimp only
  rw [Handler.shallow]
  exact evaluation e (ρ := id) (fun _ => rfl) rfl

/-- The second branch is a thunk in the trace semantics. It resumes
    the original continuation, without implicitly reinstalling h. -/
theorem retry (z : Zone n) (allow key tail vals σ x k i j) :
    let e : Reply n := .test (.resume i) (.lit (.bit true)) (.resume j)
    let h : Handler n := ⟨z,allow,⟨key,none,(lower id e).compile,none⟩ :: tail,vals⟩
    h.run σ (.ask (origin z key) x k) =
      (k i).bind fun r => match r with
        | some (.bit true) => .ret (some (.bit true))
        | some (.bit false) => k j
        | _ => .ret none := by
  dsimp only
  rw [shallow]
  apply congrArg (Trace.bind (k i))
  funext v
  rcases v with _|⟨_|b|_⟩ <;> first | rfl | cases b <;> rfl

end Fresh.Effect.Branch.Reply
