import Fresh.ScriptRowStages
import Fresh.ScriptDictionaryDispatch

/-! §5.3, §7.3. Interpret one stage of a consumer. Each invocation may
    ignore its argument or force it through one of the listed routes.
    Handler arms receive the bare continuation. A resumed suffix may
    bypass the handler if the route table includes an unfiltered path. -/
namespace Fresh.Effect.ScriptRows.Composition.Stage.Execution

variable {n : Nat} {A B : Type}

abbrev Good (r : Row n) (t : Trace n A) := t.Fits r (fun _ => True)

structure Handler (n : Nat) (A B : Type) where
  value : A → Trace n B
  arm : Key → Nat → (Nat → Trace n A) → Trace n B

def hit (p : Permission) (ks : List Key) (o : Mark n) :=
  ks.any fun k => decide (admit p o = raw k)

theorem miss (p : Permission) (ks : List Key) (o : Mark n) :
    hit p ks o = false ↔ Pass (admit p o) ks := by
  simp [hit,List.any_eq_false,Pass]

def handle (p : Permission) (ks : List Key) (h : Handler n A B) :
    Trace n A → Trace n B
  | .ret a => h.value a
  | .ask o x k =>
    if hit p ks o then h.arm o.key x k
    else .ask (release (admit p o)) x (fun b => handle p ks h (k b))

/-- For one operation this is exactly the shallow trace handler. The
    permission tests the raw occurrence before control enters the arm. -/
theorem singleton (p : Permission) (k : Key) (h : Handler n A B) (t : Trace n A) :
    handle p [k] h t =
      t.handle (raw k) (fun _ => p.allows k) h.value (h.arm k) := by
  induction t with
  | ret => rfl
  | ask o x cont ih =>
    have tests : hit p [k] o = true ↔ o = raw k ∧ p.allows k = true := by
      simp [hit,admit_raw]
    simp only [handle,Trace.handle,tests,release_admit,ih]
    split
    · rename_i eq
      rw [eq.1]; rfl
    · rfl

inductive Consumer (n : Nat) (A B : Type) where
  | skip (out : Trace n B)
  | force (ks : List Key) (h : Handler n A B)

def execute (p : Permission) (arg : Unit → Trace n A) : Consumer n A B → Trace n B
  | .skip out => out
  | .force ks h => handle p ks h (arg ())

def Checked (rs : Routes) (e d : Row n) : Consumer n A B → Prop
  | .skip out => Good d out
  | .force ks h =>
    ks ∈ rs ∧ (∀ a, Good d (h.value a)) ∧
    ∀ k ∈ ks, ∀ x cont, (∀ i, Good e (cont i)) →
      Good (fun o => d o ∨ ([] ∈ rs ∧ e o)) (h.arm k x cont)

variable {p : Permission} {rs : Routes} {e d u : Row n} {arg : Unit → Trace n A}
  {c : Consumer n A B}

theorem skip (p : Permission) (out : Trace n B) (a b : Unit → Trace n A) :
    execute p a (.skip out) = execute p b (.skip out) := rfl

theorem absent (p : Permission) (valid : Checked [] e d c) :
    ∃ out, Good d out ∧ ∀ f, execute p f c = out := by
  cases c with
  | skip out => exact ⟨out,valid,fun _ => rfl⟩
  | force ks h => exact False.elim (List.not_mem_nil valid.1)

theorem sound (valid : Checked rs e d c) (input : Good e (arg ())) :
    Good (instantiate p rs e d) (execute p arg c) := by
  cases c with
  | skip out =>
    exact Trace.Fits.mono (show Good d out from valid) (fun _ z => .inl z) (fun _ => id)
  | force ks h =>
    obtain ⟨path,value,arm⟩ := valid
    rw [execute]
    generalize arg () = t at input ⊢
    induction t with
    | ret x => exact (value x).mono (fun _ z => .inl z) (fun _ => id)
    | ask o x k ih =>
      rw [handle]
      split
      · rename_i caught
        obtain ⟨key,m,eq⟩ := List.any_eq_true.mp caught
        have label : o.key = key := congrArg Mark.key ((admit_raw p o key).mp
          (of_decide_eq_true eq)).1
        rw [label]
        refine (arm key m x k input.2).mono ?_ (fun _ => id)
        rintro y (z|⟨bypass,z⟩)
        · exact .inl z
        · exact .inr ⟨z,(project_exact p rs y).mpr ⟨[],bypass,by simp [Pass]⟩⟩
      · rename_i pass
        rw [release_admit]
        exact ⟨.inr ⟨input.1,(project_exact p rs o).mpr
          ⟨ks,path,(miss p ks o).mp (Bool.eq_false_iff.mpr pass)⟩⟩,
          fun i => ih i (input.2 i)⟩

/-- Least over all traces and consumers with these contracts. The
    row of a particular method may overestimate that method's sends. -/
theorem principal (a : A) (b : B) (p : Permission) (rs : Routes) (e d u : Row n) :
    (∀ o, instantiate p rs e d o → u o) ↔
      ∀ (arg : Unit → Trace n A) (c : Consumer n A B),
        Checked rs e d c → Good e (arg ()) → Good u (execute p arg c) := by
  constructor
  · intro le f c valid input
    exact (sound valid input).mono le (fun _ => id)
  · rintro all o (direct|⟨source,accept⟩)
    · have test := all (fun _ => .ret a) (.skip (.ask o 0 fun _ => .ret b))
        ⟨direct,fun _ => trivial⟩ trivial
      exact test.1
    · obtain ⟨ks,path,pass⟩ := (project_exact p rs o).mp accept
      let done : Handler n A B := ⟨fun _ => .ret b, fun _ _ _ => .ret b⟩
      have test := all (fun _ => .ask o 0 fun _ => .ret a) (.force ks done)
        ⟨path,fun _ => trivial,fun _ _ _ _ _ => trivial⟩ ⟨source,fun _ => trivial⟩
      rw [execute,handle,(miss p ks o).mpr pass,release_admit] at test
      exact test.1

theorem graph (a : A) (b : B) (g : Filtered) (origins : List Nat) (dst : Nat)
    (p : Permission) (e d u : Row n) :
    (∀ o, d o ∨ (e o ∧ ∃ src ∈ origins, dst ∈ g.routes (Filtered.probe (admit p o)) src) → u o) ↔
      ∀ (f : Unit → Trace n A) (c : Consumer n A B),
        Checked (routes g origins dst) e d c → Good e (f ()) → Good u (execute p f c) := by
  simp only [← graph_exact]
  exact principal a b p _ e d u

open Prerequisites.RowEq.Dispatch in
theorem dictionary {r s cs code g recv ops t} {c : Consumer n (Option Int) B}
    (found : resolve r s cs code g recv = some (ops,t))
    (valid : Checked rs (MethodBody.offers ops) d c)
    (arg : Int) (depth : Nat) (op : Key) (a b : Nat) :
    Warranted r s cs code g recv ops t ∧
    Good (result (consume p (MethodBody.offers ops) d fun y => ∃ ks ∈ rs, Pass y ks))
      (execute p (fun _ => RecursiveMember.replay op a b (run t arg depth)) c) := by
  rw [← release_exact]
  exact ⟨Prerequisites.RowEq.Dispatch.exact.mp found,
    sound valid (Prerequisites.RowEq.Dispatch.sound found arg depth op a b).2⟩

end Fresh.Effect.ScriptRows.Composition.Stage.Execution
