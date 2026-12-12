import Fresh.EffectStackDeck

/-! A frame may close over multiple older resumptions. Nothing here
    contains the list machine's frames or a host resumption function. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {n : Nat}

structure Env (α : Type) where
  vars : List Value := []
  slots : List (List (Window α)) := []

def Env.put (s : Env α) (v : Value) := {s with vars := v :: s.vars}
def Env.push (s : Env α) (r : Saved α) := {s with slots := r :: s.slots}

inductive Packet (n : Nat) (α : Type) where
  | value (v : Value)
  | request (o : Mark n) (x : Nat) (forward : List (Window α))

inductive Layer (n : Nat) where
  | seq (body : Instr n) (s : Env (Layer n))
  | tag (name : String)
  | zero
  | cases (arms : Table n) (s : Env (Layer n))
  | handler (ops values : Table n) (s : Env (Layer n))
  | check (body : Instr n) (v : Value) (rest : Table n)
      (subj : Packet n (Layer n)) (s : Env (Layer n))

abbrev Local (n : Nat) := Env (Layer n)
abbrev Event (n : Nat) := Packet n (Layer n)
abbrev Segment (n : Nat) := Saved (Layer n)

inductive Control (n : Nat) where
  | eval (code : Instr n) (s : Local n)
  | ret (v : Option Value)
  | ask (o : Mark n) (x : Nat) (rev : Segment n)
  | scan (arms : Table n) (subj : Event n) (s : Local n)

abbrev Config (n : Nat) := Control n × Deck (Layer n)

/- The projection is for the simulation proof only. -/
mutual
  def layer : Layer n → Frame n
    | .seq b s => .seq b (env s)
    | .tag t => .tag t
    | .zero => .zero
    | .cases a s => .cases a (env s)
    | .handler a b s => .handler a b (env s)
    | .check b v t x s => .check b v t (event x) (env s)

  def env : Env (Layer n) → Locals n
    | ⟨vars,slots⟩ => ⟨vars,locals slots⟩

  def event : Packet n (Layer n) → Input n
    | .value v => .value v
    | .request o x k => .request o x (segment k)

  def locals : List (List (Window (Layer n))) → List (Stack n)
    | [] => []
    | r :: rs => segment r :: locals rs

  def segment : List (Window (Layer n)) → Stack n
    | [] => []
    | w :: ws => projectWindow w ++ segment ws

  def projectWindow : Window (Layer n) → Stack n
    | ⟨data,lo,hi⟩ => ((projectArray data).drop lo).take (min hi data.size - lo)

  def projectArray : Array (Layer n) → Stack n
    | ⟨l⟩ => layers l

  def layers : List (Layer n) → Stack n
    | [] => []
    | a :: as => layer a :: layers as
end

theorem layers_map (xs : List (Layer n)) : layers xs = xs.map layer := by
  induction xs <;> simp [layers, *]

theorem segment_map (r : Segment n) : segment r = (saved r).map layer := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨⟨data⟩,lo,hi⟩ := w
    simp [segment,projectWindow,projectArray,layers_map,ih,saved,Window.view,Window.size]

theorem slots_map (rs : List (Segment n)) : locals rs = rs.map segment := by
  induction rs <;> simp [locals, *]

theorem env_map (s : Local n) : env s = ⟨s.vars,s.slots.map segment⟩ := by
  cases s
  simp [env,slots_map]

def control : Control n → Cmd n
  | .eval b s => .eval b (env s)
  | .ret v => .ret v
  | .ask o x r => .ask o x (segment r)
  | .scan a x s => .scan a (event x) (env s)

def project (q : Config n) : State n := (control q.1,q.2.view.map layer)

end Fresh.Effect.Branch.Machine.Seg
