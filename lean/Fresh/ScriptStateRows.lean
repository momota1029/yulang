import Fresh.ScriptCollectorCheck
import Fresh.ScriptHandlerState

/-! A curried handler with one computation parameter. Earlier arrows may
    collect values but cannot force the action. At saturation the graph
    separates the residual from requests introduced by the arms. -/
namespace Fresh.Effect.ScriptRows.StateRows
open CollectorCheck ScriptHandlerState

structure Report where
  action : Nat
  earlier : List Nat
  result : Nat
  edges : List (Nat × Nat × List Pair)
  starts : List (Nat × Pair)
  allowed : List Nat
  excluded : List Pair
  emitted : List Pair

namespace Report
variable (r : Report) {n : Nat}

def graph : Filtered :=
  ⟨(r.action,.formal 0) :: r.starts.map (fun (i,k) => (i,.operation (key k))),
    r.edges.map fun (i,j,ks) => ⟨i,j,ks.map key⟩⟩

def mask : Permission := .only r.allowed

def allow : Atom → Permission
  | .operation _ => .glob
  | _ => r.mask

def actual (input : Row n) := Atom.eval (fun _ => input) (fun _ _ => False)

def forced (i : Nat) (input : Row n) : Row n := fun x =>
  ∀ m, r.graph.Admissible r.allow (actual input) m → ∃ y, m i y ∧ release y = x

def localKeys (i : Nat) :=
  (r.starts.filter fun (j,k) => decide (i ∈ r.graph.routes (.operation (key k)) j)).map
    fun p => key p.2

def check :=
  (r.earlier.all fun i =>
    decide (i ∉ r.graph.routes (.formal 0) r.action) && (r.localKeys i).isEmpty) &&
  decide (r.result ∈ r.graph.routes (.formal 0) r.action) &&
  CollectorCheck.Report.agrees (r.excluded.map key) (r.graph.removed r.mask r.action r.result) &&
  CollectorCheck.Report.agrees (r.emitted.map key) (r.localKeys r.result)

def projected (input : Row n) : Row n := fun x =>
  (input x ∧ ∀ k ∈ r.excluded.map key, x ≠ raw k) ∨ ∃ k ∈ r.emitted.map key, x = raw k

theorem paths (i : Nat) (input : Row n) (x : Mark n) :
    r.forced i input x ↔
      (input x ∧ i ∈ r.graph.routes (Filtered.probe (admit r.mask x)) r.action) ∨
      ∃ k ∈ r.localKeys i, x = raw k := by
  have least : r.forced i input x ↔
      ∃ y, r.graph.trace r.allow (actual input) i y ∧ release y = x :=
    ⟨fun h => h _ (r.graph.admissible ..),fun ⟨y,h,e⟩ m ok =>
      ⟨y,r.graph.minimal _ _ ok _ _ h,e⟩⟩
  rw [least]
  constructor
  · rintro ⟨_,⟨s,mem,y,hy,rfl,path⟩,rfl⟩
    rw [release_admit]
    rcases List.mem_cons.mp mem with eq | tail
    · subst s
      exact .inl ⟨hy,path⟩
    obtain ⟨⟨j,k⟩,start,rfl⟩ := List.mem_map.mp tail
    change y = raw (key k) at hy
    subst y
    have eq : admit .glob (raw (n := n) (key k)) = raw (key k) :=
      (admit_raw ..).mpr ⟨rfl,rfl⟩
    refine .inr ⟨key k,List.mem_map.mpr ⟨(j,k),List.mem_filter.mpr ⟨start,?_⟩,rfl⟩,rfl⟩
    apply decide_eq_true
    change i ∈ r.graph.routes (Filtered.probe (admit .glob (raw (n := n) (key k)))) j at path
    rw [eq] at path
    simpa [Filtered.probe,raw,origin] using path
  · rintro (⟨hx,path⟩ | ⟨k,m,rfl⟩)
    · exact ⟨_,⟨(r.action,.formal 0),.head _,x,hx,rfl,path⟩,release_admit ..⟩
    obtain ⟨⟨j,p⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨start,path⟩ := List.mem_filter.mp mem
    refine ⟨_,⟨(j,.operation (key p)),.tail _ (List.mem_map.mpr ⟨(j,p),start,rfl⟩),
      raw (key p),rfl,rfl,?_⟩,release_admit ..⟩
    change i ∈ r.graph.routes (Filtered.probe (admit .glob (raw (n := n) (key p)))) j
    rw [(admit_raw ..).mpr ⟨rfl,rfl⟩]
    simpa [Filtered.probe,raw,origin] using of_decide_eq_true path

theorem partial_empty (ok : r.check = true) (i : Nat) (stage : i ∈ r.earlier)
    (input : Row n) (x : Mark n) : ¬r.forced i input x := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.isEmpty_iff] at ok
  obtain ⟨unreachable,empty⟩ := ok.1.1.1 i stage
  rw [r.paths,empty]
  rintro (⟨_,path⟩ | ⟨_,no,_⟩)
  · exact unreachable (r.graph.reaches path)
  · contradiction

theorem exact (ok : r.check = true) (input : Row n) :
    r.forced r.result input = r.projected input := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,CollectorCheck.Report.agrees_iff] at ok
  funext x
  apply propext
  rw [r.paths,Filtered.route_exact]
  simp only [ok.1.1.2,true_and,projected,ok.1.2,ok.2]

end Report

variable {n w : Nat} {V A B : Type}

/-- Sequential arm code. A plain resume runs the action's suffix. An
    installed resume takes a new state vector, independently on each shot. -/
inductive Code (w : Nat) (V A B : Type) where
  | done (v : B)
  | send (op : Key) (x : Nat) (next : Nat → Code w V A B)
  | bare (a : Nat) (next : A → Code w V A B)
  | again (a : Nat) (state : Args w V) (next : B → Code w V A B)

def Code.valid (r : Report) : Code w V A B → Prop
  | .done _ => True
  | .send op _ next => op ∈ r.emitted.map key ∧ ∀ a, (next a).valid r
  | .bare _ next => r.excluded = [] ∧ ∀ a, (next a).valid r
  | .again _ _ next => ∀ a, (next a).valid r

def Code.eval (k : Nat → Trace n A) (install : Nat → Args w V → Trace n B) :
    Code w V A B → Trace n B
  | .done b => .ret b
  | .send op x next => .ask (raw op) x fun a => (next a).eval k install
  | .bare a next => (k a).bind fun v => (next v).eval k install
  | .again a s next => (install a s).bind fun v => (next v).eval k install

def within (r : Report) (input : Row n) : Row (n+1) :=
  fun x => ∃ y, input y ∧ admit r.mask y = x

def bound (r : Report) (input : Row n) : Row (n+1) :=
  fun x => r.projected input (release x)

abbrev safe (row : Row n) (t : Trace n A) := t.Fits row (fun _ => True)

theorem sequence {row : Row n} {t : Trace n A} {f : A → Trace n B}
    (first : safe row t) (next : ∀ a, safe row (f a)) : safe row (t.bind f) :=
  (first.bind (Q := fun _ => True) (f := f) (fun a _ => next a)).mono
    (fun _ h => h.elim id id) (fun _ => id)

theorem Code.sound (r : Report) (input : Row n) (c : Code w V A B)
    (ok : c.valid r) (k : Nat → Trace (n+1) A) (install : Nat → Args w V → Trace (n+1) B)
    (rawK : ∀ a, safe (within r input) (k a))
    (deep : ∀ a s, safe (bound r input) (install a s)) :
    safe (bound r input) (c.eval k install) := by
  induction c with
  | done => exact True.intro
  | send op x next ih =>
    exact ⟨.inr ⟨op,ok.1,rfl⟩,fun a => ih a (ok.2 a)⟩
  | bare a next ih =>
    refine sequence ((rawK a).mono ?_ (fun _ => id)) (fun v => ih v (ok.2 v))
    rintro _ ⟨y,mem,rfl⟩
    rw [bound,release_admit]
    exact .inl ⟨mem,by simp [ok.1]⟩
  | again a s next ih => exact sequence (deep a s) fun v => ih v (ok v)

structure Program (w : Nat) (V A B : Type) where
  matchesOp : Key → Nat → Args w V → Bool
  value : A → Args w V → B
  arm : Key → Nat → Args w V → Code w V A B

namespace Program
variable (p : Program w V A B) (r : Report)

def handler (m : Nat) : Handler m w V A B where
  accepts op x s := decide (op = raw op.key) && p.matchesOp op.key x s
  value a s := .ret (p.value a s)
  arm op x s k install := (p.arm op.key x s).eval k install

def Valid :=
  (∀ op ∈ r.excluded.map key, ∀ x s, p.matchesOp op x s = true) ∧
  (∀ op x s, p.matchesOp op x s = true → (p.arm op x s).valid r)

def execute (base : Nat) (cells : ScriptHandler.Cells V) (t : Trace n A) : Trace n B :=
  Collect.moveMarks release (ScriptHandlerState.execute (p.handler (n+1)) base
    (Collect.moveMarks (admit r.mask) t) cells)

theorem execution (checked : r.check = true) (valid : p.Valid r) (input : Row n)
    (base : Nat) (cells : ScriptHandler.Cells V) (t : Trace n A) (h : safe input t) :
    safe (r.forced r.result input) (p.execute r base cells t) := by
  have admitted : safe (within r input) (Collect.moveMarks (admit r.mask) t) := by
    induction t with
    | ret => exact True.intro
    | ask op _ _ ih => exact ⟨⟨op,h.1,rfl⟩,fun a => ih a (h.2 a)⟩
  have runSafe (u : Trace (n+1) A) (s : Args w V) (hu : safe (within r input) u) :
      safe (bound r input) (run (p.handler (n+1)) u s) := by
    induction u generalizing s with
    | ret => exact True.intro
    | ask op x k ih =>
      rw [run]
      split
      · next hit =>
        exact Code.sound r input _ (valid.2 _ _ _ (Bool.and_eq_true_iff.mp hit).2)
          k _ hu.2 fun a s' => ih a s' (hu.2 a)
      · next miss =>
        refine ⟨?_,fun a => ih a s (hu.2 a)⟩
        obtain ⟨y,hy,e⟩ := hu.1
        subst op
        rw [bound,release_admit]
        refine .inl ⟨hy,?_⟩
        intro j mem eq
        have found := (CollectorCheck.Report.agrees_iff ..).mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 j |>.mp mem
        have yes := (Bool.and_eq_true_iff.mp (List.mem_filter.mp found).2).1
        rw [(admit_raw ..).mpr ⟨eq,yes⟩] at miss
        exact miss (Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,valid.1 _ mem x s⟩)
  have out (u : Trace (n+1) B) (hu : safe (bound r input) u) :
      safe (r.projected input) (Collect.moveMarks release u) := by
    induction u with
    | ret => exact True.intro
    | ask _ _ _ ih => exact ⟨hu.1,fun a => ih a (hu.2 a)⟩
  rw [r.exact checked,execute,ScriptHandlerState.compile]
  exact out _ (runSafe _ _ admitted)

end Program
end Fresh.Effect.ScriptRows.StateRows
