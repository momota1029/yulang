import Fresh.Refine

namespace Fresh.Refine

/-- A single pass returns a result, a permanent clash, or one necessary constructor. -/
def visit (p : Nat → I) (env : List T) (n : Nat) : Raw → Check T
  | .var i => match env[i]? with
    | some x => .ok x
    | none => .error .clash
  | .lit b => .ok (.atom b)
  | .lam b => do
    let t ← visit p ((p n).asType :: env) (n+1) b
    return .arr (p n) t
  | .record k a => do return .field k (← visit p env n a)
  | .get a k => do pick k (← visit p env n a)
  | .app f a => do
    let t ← visit p env n f
    let u ← visit p env (n + f.slots) a
    call u t
  | .branch c a b => do
    let t ← visit p env n c
    compare t (.atom .bool)
    merge (visit p env (n+c.slots) a) (visit p env (n+c.slots+a.slots) b)

def inst (p : Nat → I) (σ : Assignment) : Assignment := fun n => (p n).read σ

theorem visit_ok (p env n e) : Computes (visit p env n e)
    (fun σ => infer (env.map (T.read σ)) (decorate (inst p σ) n e)) := by
  induction e generalizing env n with
  | var i =>
    cases he : env[i]? with
    | none => simp [visit, decorate, infer, he]; exact Sim.fail
    | some x => simp [visit, decorate, infer, he]; exact Sim.ret x
  | lit b => exact Sim.ret (T.atom b)
  | lam b ih =>
    simp only [visit, decorate, infer]
    have h := ih ((p n).asType :: env) (n+1)
    simp only [List.map_cons, I.read_asType] at h
    exact h.bind (read' := T.read) (step := fun x => .ok (.arr (p n) x))
      (g := fun σ x => some (Ty.arr (inst p σ n) x)) (fun x => Sim.ret (T.arr (p n) x))
  | record k a ih =>
    simp only [visit, decorate, infer]
    exact (ih env n).bind (read' := T.read) (step := fun x => .ok (.field k x))
      (g := fun _ x => some (Ty.field k x)) (fun x => Sim.ret (T.field k x))
  | get a k ih =>
    simp only [visit, decorate, infer]
    exact (ih env n).bind (step := pick k) (g := fun _ => project k) (pick_ok k)
  | app f a fi ai =>
    simp only [visit, decorate, infer]
    refine (fi env n).bind (read' := T.read)
      (step := fun t => (visit p env (n+f.slots) a).bind fun u => call u t)
      (g := fun σ t => do
        let u ← infer (env.map (T.read σ)) (decorate (inst p σ) (n+f.slots) a)
        invoke u t) ?_
    intro t
    exact (ai env (n+f.slots)).bind (step := fun u => call u t)
      (g := fun σ u => invoke u (t.read σ)) (fun u => call_ok u t)
  | branch c a b ci ai bi =>
    simp only [visit, decorate, infer]
    let r := merge (visit p env (n+c.slots) a) (visit p env (n+c.slots+a.slots) b)
    let answers := fun σ => do
      let x ← infer (env.map (T.read σ)) (decorate (inst p σ) (n+c.slots) a)
      let y ← infer (env.map (T.read σ)) (decorate (inst p σ) (n+c.slots+a.slots) b)
      return Ty.join x y
    refine (ci env n).bind (read' := T.read)
      (step := fun t => (compare t (.atom .bool)).bind fun _ => r)
      (g := fun σ t => (ensure (accepts t (.atom .bool))).bind fun _ => answers σ) ?_
    intro t
    exact (compare_correct t (.atom .bool)).bind (step := fun _ => r)
      (g := fun σ _ => answers σ) (fun _ => merge_ok (ai env _) (bi env _))

abbrev Frame := List I

def run (Γ : Env) (e : Raw) (p : Frame) : Check T :=
  visit (fun n => p[n]?.getD .any) (Γ.map T.rigid) 0 e

theorem run_ok (Γ e p) (len : List.length p = Raw.slots e) :
    Computes (run Γ e p) (fun σ => (synth Γ e).instantiate (p.map (I.read σ))) := by
  have h := visit_ok (fun n => p[n]?.getD .any) (Γ.map T.rigid) 0 e
  have eq (σ : Assignment) :
      inst (fun n => p[n]?.getD .any) σ = assign (p.map (I.read σ)) := by
    funext n
    cases hn : p[n]? <;> simp [inst, assign, hn, I.read]
  simp [List.map_map, Function.comp_def, T.read_rigid, eq] at h
  have eqn (σ : Assignment) := instantiate_eq Γ e (p.map (I.read σ)) (by simp [len])
  simp only [eqn]
  exact h

/-- Assign each binder an offset once, before the sequence of refinement passes. -/
abbrev Code := (Nat → I) → List T → Check T

def compile (n : Nat) : Raw → Nat × Code
  | .var i => (n, fun _ env => match env[i]? with
    | some x => .ok x
    | none => .error .clash)
  | .lit b => (n, fun _ _ => .ok (.atom b))
  | .lam b =>
    let (m, body) := compile (n+1) b
    (m, fun p env => do
      let i := p n
      return .arr i (← body p (i.asType :: env)))
  | .record k a =>
    let (m, field) := compile n a
    (m, fun p env => do return .field k (← field p env))
  | .get a k =>
    let (m, receiver) := compile n a
    (m, fun p env => do pick k (← receiver p env))
  | .app f a =>
    let (m, fn) := compile n f
    let (l, arg) := compile m a
    (l, fun p env => do
      let t ← fn p env
      let u ← arg p env
      call u t)
  | .branch c a b =>
    let (m, cond) := compile n c
    let (l, yes) := compile m a
    let (r, no) := compile l b
    (r, fun p env => do
      let t ← cond p env
      compare t (.atom .bool)
      merge (yes p env) (no p env))

theorem compile_ok (n e) :
    compile n e = (n + e.slots, fun p env => visit p env n e) := by
  induction e generalizing n <;> simp [compile, visit, *, Raw.slots, Nat.add_assoc]

def prepare (Γ : Env) (e : Raw) : Frame → Check T :=
  let code := (compile 0 e).2
  let env := Γ.map T.rigid
  fun p =>
    let inputs := p.toArray
    code (fun i => inputs[i]?.getD .any) env

theorem prepare_ok (Γ e) : prepare Γ e = run Γ e := by
  funext p
  simp [prepare, compile_ok, run]

end Fresh.Refine
