import Fresh.UnionPacked
import Fresh.UnionCaptureOrder
import Fresh.UnionTailRun

/-! A computed binding has one private entry, called only at startup.
    Its occurrences in inference are calls on the fixed dummy argument.
    Source reads require a previously initialized cell. The loaded machine
    intercepts the corresponding concrete address before charging a call. -/
namespace Fresh.Interval.UnionFlow.Capture
open Specialize
open Fresh.Mono (Index)

abbrev Cells := Index Value

def addr (i : Nat) := key i .bool

def get (slot arg i : Nat) : Expr := .call slot i (.lit arg (.bit false))

/-- The source treats a read of an uninitialized binding as stuck.
    Definitions outside the private addresses are ordinary functions. -/
def fetch (jobs : List Nat) (h : Cells) (f : Runner) : Runner := fun i v =>
  match h.read (key i v.kind) with
  | some x => .ok x
  | none => if i ∈ jobs ∧ v.kind = .bool then .stuck else f i v

def source (d : Defs) (jobs : List Nat) (h : Cells) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v =>
    eval (fetch jobs h (source d jobs h n)) (fun _ => v) (d i).body

def intercept (h : Cells) (f : Runner) : Runner := fun pc v =>
  match h.read pc with
  | some x => .ok x
  | none => f pc v

def vm (t : Specialize.Table) (h : Cells) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun pc v =>
    match t.read pc with
    | none => .stuck
    | some e => exec (Specialize.invoke (intercept h (vm t h n))) (fun _ => v) e.code []

variable {m : Module} {b : Bank} {h : Cells} {i : Nat}

/-- No recursion (or dummy argument) is needed to implement this pair
    of instructions. The equation holds for any surrounding code. -/
theorem load_cell {x} (hit : h.read (addr i) = some x)
    (b l slot arg f s k vs) :
    let next := Specialize.invoke (intercept h f)
    exec next s (emit (plan b l (get slot arg i)).body k) vs =
      exec next s k (x :: vs) := by
  simp only [get,plan,emit,exec,Specialize.invoke]
  change (intercept h f (Specialize.resolve (key i .bool) .bool) (.bit false)).bind _ = _
  rw [direct]
  simp [intercept,addr] at hit ⊢
  rw [hit]
  rfl

def Valid (b : Bank) (h : Cells) :=
  ∀ i q, b i = some q → ∀ a out, enter q a = some out →
    ∀ v, h.read (key i a) = some v → den out v.kind

theorem Valid.write {q out} {x : Value} (valid : Valid b h)
    (hit : b i = some q) (input : enter q .bool = some out) (hx : den out x.kind) :
    Valid b (h.write (addr i) x) := by
  intro j r eq a u arg v stored
  rw [Index.read_write,addr] at stored
  split at stored
  next same =>
    obtain ⟨rfl,rfl⟩ := (key_eq ..).mp same
    have := Option.some.inj (eq.symm.trans hit)
    subst r
    cases Option.some.inj (arg.symm.trans input)
    cases stored
    exact hx
  exact valid _ _ eq _ _ arg _ stored

theorem redirect {f g} (valid : Valid b h) (calls : Routes b f g) :
    Routes b (fetch [] h f) (intercept h g) := by
  intro i q hit v out arg
  simp only [fetch,intercept,List.not_mem_nil,false_and,↓reduceIte]
  cases cell : h.read (key i v.kind) with
  | none => exact calls i q hit v out arg
  | some x => exact ⟨rfl,valid _ _ hit _ _ arg _ cell⟩

theorem simulate (ok : analyze m = some b) (valid : Valid b h) (n : Nat) :
    Routes b (source m.defs [] h n) (vm (load (build m b)) h n) := by
  induction n with
  | zero => intro _ _ _ _ _ _; exact ⟨rfl,trivial⟩
  | succ n ih => exact routes_step ok (redirect valid ih)

def Stored {α : Type} (jobs pending : List Nat) (h : Index α) :=
  ∀ i ∈ jobs, i ∉ pending → ∃ v, h.read (addr i) = some v

variable {jobs pending : List Nat}

theorem Stored.write {α : Type} {h : Index α} (prev : Stored jobs (i::pending) h) (v) :
    Stored jobs pending (h.write (addr i) v) := by
  intro j mem old
  rw [Index.read_write]
  split
  · exact ⟨_,rfl⟩
  next ne => exact prev j mem (fun m => ne (by rw [(List.mem_cons.mp m).resolve_right old]))

theorem edge (decl : i ∈ m.names) {j} (call : j ∈ (m.defs i).body.targets) :
    (i,j) ∈ m.deps.graph := by
  exact List.mem_map.mpr ⟨⟨i,j,.any,.any⟩,List.mem_flatMap.mpr
    ⟨i,decl,List.mem_map.mpr ⟨j,call,rfl⟩⟩,rfl⟩

/-- Under §2.1 a missing cell cannot be read, even in an indirect
    recursive call. Thus the loaded machine need not know the pending
    initialization list or fall back to evaluating an initializer. -/
theorem ready_source (closed : m.Closed) (stored : Stored jobs pending h)
    (decl : i ∈ m.names) (ready : Ready m i pending) (n : Nat) :
    source m.defs jobs h n i = source m.defs [] h n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [source]
    apply Tail.eval_congr
    intro j mem
    have dj := closed i decl j mem
    have past : j ∉ pending := fun bad => ready j mem j bad .refl
    have next : Ready m j pending :=
      fun a arg k later p => ready j mem k later ((Components.Path.next .refl (edge dj arg)).trans p)
    funext w
    simp only [fetch,ih dj next,List.not_mem_nil,false_and,↓reduceIte]
    cases eq : h.read (key j w.kind) with
    | some => rfl
    | none =>
      refine ite_eq_right ?_
      rintro ⟨inJobs,k⟩
      obtain ⟨x,hit⟩ := stored j inJobs past
      rw [k] at eq
      exact absurd (eq.symm.trans hit) (by simp)

abbrev Step := Cells → Nat → Outcome

/-- Evaluate every initializer once in source order. Even an unused
    binding can stop startup. Only successful values are published. -/
def startUp (step : Step) (root : Nat) (h : Cells) : List Nat → Outcome
  | [] => step h root
  | i::is => (step h i).bind fun v => startUp step root (h.write (addr i) v) is

def original (d : Defs) (jobs : List Nat) (n : Nat) : Step := fun h i => source d jobs h n i (.bit false)
def loaded (t : Specialize.Table) (n : Nat) : Step := fun h i => vm t h n (addr i) (.bit false)

def Present (t : Specialize.Table) (is : List Nat) :=
  ∀ i ∈ is, ∃ e, t.read (addr i) = some e

theorem sequence_match (ok : analyze m = some b) (n root)
    (valid : Valid b h) (stored : Stored jobs pending h) (order : Ordered m pending)
    (has : Present (load (build m b)) pending) {entry}
    (main : (load (build m b)).read (addr root) = some entry) :
    Match (startUp (original m.defs jobs n) root h pending)
      (startUp (loaded (load (build m b)) n) root h pending) (fun k => k ∈ entry.returns) := by
  induction pending generalizing h with
  | nil =>
    obtain ⟨q,out,hit,input,ret⟩ := access main
    have ready : Ready m root [] := by simp [Ready]
    simp only [startUp,original,loaded,ret,
      ready_source (import_ok ok).1 stored (declared ok hit) ready]
    exact (simulate ok valid n _ q hit (.bit false) out input).sub fun k hk =>
      List.mem_filter.mpr ⟨all k,hk⟩
  | cons i is ih =>
    obtain ⟨_,ready,rest⟩ := order
    obtain ⟨e,found⟩ := has i (.head _)
    obtain ⟨q,out,hit,input,_⟩ := access found
    have eq : original m.defs jobs n h i = original m.defs [] n h i :=
      congrFun (ready_source (import_ok ok).1 stored (declared ok hit) ready n) _
    rw [startUp,startUp,eq]
    apply (simulate ok valid n _ q hit (.bit false) out input).step
    intro v hv
    exact ih (valid.write hit input hv) (stored.write v) rest (fun j hj => has j (.tail i hj))

theorem agreement {file root entry} (ok : Specialize.compile m = some file)
    (order : Ordered m jobs) (has : Present (load file) jobs)
    (main : (load file).read (addr root) = some entry) (n) :
    Match (startUp (original m.defs jobs n) root .empty jobs)
      (startUp (loaded (load file) n) root .empty jobs) (fun k => k ∈ entry.returns) := by
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact sequence_match h n root (by simp [Valid]) (fun i mem miss => False.elim (miss mem))
    order has main

def prepare (m : Module) (root : Nat) (jobs : List Nat) : Option (Packed × List Base) := do
  if root ∈ jobs ∨ check m jobs = false then none else
    let p ← emitPacked m
    let file ← unpack p
    let t := load file
    if jobs.all (fun j => (t.read (addr j)).isSome) then
      let e ← t.read (addr root)
      return (p,e.returns)
    else none

def Supports (m : Module) (root : Nat) (jobs : List Nat) (r : Ty Base) :=
  root ∉ jobs ∧ Ordered m jobs ∧
  (∀ i ∈ jobs, ∃ u, m.Supports i .bool u) ∧ m.Supports root .bool r

theorem prepared (m root jobs p ks) :
    prepare m root jobs = some (p,ks) ↔
    root ∉ jobs ∧ Ordered m jobs ∧ ∃ file e, Specialize.compile m = some file ∧
      p = pack m file ∧ Present (load file) jobs ∧
      (load file).read (addr root) = some e ∧ ks = e.returns := by
  by_cases hr : root ∈ jobs
  · simp [prepare,hr]
  cases order : check m jobs with
  | false => simp [prepare,hr,← checked,order]
  | true =>
    cases ok : Specialize.compile m with
    | none => simp [prepare,hr,order,emitPacked,ok]
    | some file =>
      simp only [prepare,hr,← checked,order,emitPacked,ok,Option.map_some,
        restored ok,bind,Option.bind,not_false_eq_true,Option.some.injEq,
        Bool.true_eq_false,false_or,↓reduceIte,true_and]
      split
      next all =>
        have has : Present (load file) jobs :=
          fun i mem => Option.isSome_iff_exists.mp (List.all_eq_true.mp all i mem)
        cases hit : (load file).read (addr root) <;> simp [has,hit,eq_comm]
      next miss =>
        have no : ¬ Present (load file) jobs :=
          fun h => miss (List.all_eq_true.mpr fun i mem => Option.isSome_iff_exists.mpr (h i mem))
        simp [no]

theorem complete (m root jobs r) :
    Supports m root jobs r ↔
    ∃ p ks, prepare m root jobs = some (p,ks) ∧ ∀ k ∈ ks, r k := by
  constructor
  · rintro ⟨fresh,order,init,main⟩
    obtain ⟨e,h,upper⟩ := (Specialize.exact_result ..).mp main
    obtain ⟨file,ok,hit⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨pack m file,e.returns,(prepared ..).mpr ⟨fresh,order,file,e,ok,rfl,?_,hit,rfl⟩,upper⟩
    intro i mem
    obtain ⟨f,u,eq,found⟩ := (Specialize.complete ..).mpr (init i mem)
    cases Option.some.inj (eq.symm.trans ok)
    exact ⟨u,found⟩
  · rintro ⟨p,ks,built,upper⟩
    obtain ⟨fresh,order,file,e,ok,_,has,hit,rfl⟩ := (prepared ..).mp built
    refine ⟨fresh,order,?_,(Specialize.principal ok hit r).mpr upper⟩
    intro i mem
    obtain ⟨u,entry⟩ := has i mem
    exact (Specialize.complete ..).mp ⟨file,u,ok,entry⟩

theorem end_to_end {root p ks} (ok : prepare m root jobs = some (p,ks)) :
    ∃ file, unpack p = some file ∧ ∀ n,
      Match (startUp (original m.defs jobs n) root .empty jobs)
        (startUp (loaded (load file) n) root .empty jobs) (fun k => k ∈ ks) := by
  obtain ⟨_,order,file,e,built,rfl,has,hit,rfl⟩ := (prepared ..).mp ok
  exact ⟨file,restored built,agreement built order has hit⟩

end Fresh.Interval.UnionFlow.Capture
