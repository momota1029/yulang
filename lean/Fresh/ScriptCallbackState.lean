import Fresh.ScriptReply
import Fresh.ScriptPermission

/-! §5.2–5.5. A callback retained by a handler and its action cross
    different boundaries. Reinstalling around k (f ()) can recursively
    request the same operation, including before k is entered. -/
namespace Fresh.Effect.ScriptRows.CallbackState
open CollectorCheck StateRows
variable {n : Nat}

structure Source where
  callback : Permission
  action : Permission
  trigger : Pair
  answer : Pair
  value : Nat

namespace Source
variable (d : Source)

def keys := [key d.trigger,key d.answer]

def cut (p : Permission) := d.keys.filter p.allows

def survives (p : Permission) (x : Mark n) := ∀ k ∈ d.cut p, x ≠ raw k

theorem pass (p : Permission) (x : Mark n) :
    d.survives p x ↔ admit p x ≠ raw (key d.trigger) ∧ admit p x ≠ raw (key d.answer) := by
  simp only [survives,cut,List.mem_filter,keys,List.mem_cons,List.not_mem_nil,or_false,
    ne_eq,admit_raw]
  constructor
  · intro h
    exact ⟨fun a => h _ ⟨.inl rfl,a.2⟩ a.1, fun a => h _ ⟨.inr rfl,a.2⟩ a.1⟩
  · rintro ⟨a,b⟩ k ⟨rfl | rfl,y⟩ e
    · exact a ⟨e,y⟩
    · exact b ⟨e,y⟩

/-- All finite observations are quantified below. None ends an
    observation before the next transfer, without forcing a result. -/
def run (f : Trace n Nat) : Nat → Trace n Nat → Trace n (Option Nat)
  | 0, _ => .ret none
  | _+1, .ret v => .ret (some v)
  | m+1, .ask o x k =>
    if o = raw (key d.trigger) then run f m (f.bind k)
    else if o = raw (key d.answer) then run f m (k d.value)
    else .ask o x fun a => run f m (k a)

def invoke (f t : Trace n Nat) (m : Nat) :=
  Collect.moveMarks release (d.run (Collect.moveMarks (admit d.callback) f) m
    (Collect.moveMarks (admit d.action) t))

def output (cb arg : Row n) : Row n := fun x =>
  (cb x ∧ d.survives d.callback x) ∨ (arg x ∧ d.survives d.action x)

def Covers (cb arg out : Row n) :=
  ∀ f t m, safe cb f → safe arg t → safe out (d.invoke f t m)

theorem sound (cb arg : Row n) : d.Covers cb arg (d.output cb arg) := by
  intro f t m hf ht
  let inside : Row (n+1) := fun o => ∃ x,
    (cb x ∧ admit d.callback x = o) ∨ (arg x ∧ admit d.action x = o)
  have enter (p : Permission) (q : Row n) (u : Trace n Nat) (ok : safe q u)
      (seed : ∀ x, q x → inside (admit p x)) : safe inside (Collect.moveMarks (admit p) u) := by
    induction u with
    | ret => exact True.intro
    | ask _ _ _ ih => exact ⟨seed _ ok.1, fun a => ih a (ok.2 a)⟩
  have ready := enter d.callback cb f hf fun x h => ⟨x,.inl ⟨h,rfl⟩⟩
  have go (u : Trace (n+1) Nat) (hu : safe inside u) :
      safe (d.output cb arg) (Collect.moveMarks release
        (d.run (Collect.moveMarks (admit d.callback) f) m u)) := by
    induction m generalizing u with
    | zero => exact True.intro
    | succ m ih =>
      cases u with
      | ret => exact True.intro
      | ask o x k =>
        rw [run]
        split
        · exact ih _ (sequence ready hu.2)
        · rename_i miss
          split
          · exact ih _ (hu.2 _)
          · rename_i other
            refine ⟨?_,fun a => ih _ (hu.2 a)⟩
            obtain ⟨y, ⟨mem,rfl⟩ | ⟨mem,rfl⟩⟩ := hu.1
            · rw [release_admit]
              exact .inl ⟨mem,(d.pass ..).mpr ⟨miss,other⟩⟩
            · rw [release_admit]
              exact .inr ⟨mem,(d.pass ..).mpr ⟨miss,other⟩⟩
  exact go _ (enter d.action arg t ht fun x h => ⟨x,.inr ⟨h,rfl⟩⟩)

/-- The callback row is needed when the trigger can reach its arm.
    A single argument request followed by one callback request suffices. -/
theorem principal (cb arg out : Row n)
    (allowed : d.action.allows (key d.trigger) = true) (hit : arg (raw (key d.trigger))) :
    d.Covers cb arg out ↔ ∀ o, d.output cb arg o → out o := by
  constructor
  · intro all o h
    rcases h with ⟨mem,left⟩ | ⟨mem,left⟩
    · obtain ⟨a,b⟩ := (d.pass ..).mp left
      have t := all (.ask o 0 .ret) (.ask (raw (key d.trigger)) 0 .ret) 2
        ⟨mem,fun _ => True.intro⟩ ⟨hit,fun _ => True.intro⟩
      rw [invoke,Collect.moveMarks,Collect.moveMarks,(admit_raw ..).mpr ⟨rfl,allowed⟩,
        run,ite_eq_left rfl,Trace.bind,run,ite_eq_right a,ite_eq_right b,Collect.moveMarks,release_admit] at t
      exact t.1
    · obtain ⟨a,b⟩ := (d.pass ..).mp left
      have t := all (.ret 0) (.ask o 0 .ret) 1 True.intro ⟨mem,fun _ => True.intro⟩
      rw [invoke,Collect.moveMarks,Collect.moveMarks,run,ite_eq_right a,ite_eq_right b,
        Collect.moveMarks,release_admit] at t
      exact t.1
  · intro incl f t m hf ht
    exact (d.sound cb arg f t m hf ht).mono incl (fun _ => id)

end Source

structure Report where
  source : Source
  cb : Nat
  arg : Nat
  partialResult : Nat
  result : Nat
  edges : List (Nat × Nat × List Pair)
  cbRemoved : List Pair
  argRemoved : List Pair

namespace Report
variable (r : Report)

def graph : Filtered :=
  ⟨[(r.cb,.formal 0),(r.arg,.formal 1)],r.edges.map fun (i,j,xs) => ⟨i,j,xs.map key⟩⟩

def allow : Atom → Permission
  | .formal 0 => r.source.callback
  | _ => r.source.action

def env (cb arg : Row n) : Atom → Row n
  | .formal 0 => cb
  | _ => arg

def forced (cb arg : Row n) (i : Nat) : Row n := fun x =>
  ∀ m, r.graph.Admissible r.allow (env cb arg) m → ∃ y, m i y ∧ release y = x

def projected (cb arg : Row n) : Row n := fun x =>
  (cb x ∧ ∀ k ∈ r.cbRemoved.map key, x ≠ raw k) ∨
  (arg x ∧ ∀ k ∈ r.argRemoved.map key, x ≠ raw k)

def check :=
  decide (r.partialResult ∉ r.graph.routes (.formal 0) r.cb ∧
    r.partialResult ∉ r.graph.routes (.formal 0) r.arg ∧
    r.result ∈ r.graph.routes (.formal 0) r.cb ∧
    r.result ∈ r.graph.routes (.formal 0) r.arg) &&
  CollectorCheck.Report.agrees (r.cbRemoved.map key) (r.graph.removed r.source.callback r.cb r.result) &&
  CollectorCheck.Report.agrees (r.argRemoved.map key) (r.graph.removed r.source.action r.arg r.result) &&
  CollectorCheck.Report.agrees (r.cbRemoved.map key) (r.source.cut r.source.callback) &&
  CollectorCheck.Report.agrees (r.argRemoved.map key) (r.source.cut r.source.action) &&
  r.source.action.allows (key r.source.trigger) && decide (r.source.trigger ≠ r.source.answer)

theorem exact (ok : r.check = true) (cb arg : Row n) :
    (∀ o, ¬r.forced cb arg r.partialResult o) ∧
    r.forced cb arg r.result = r.projected cb arg ∧
    r.projected cb arg = r.source.output cb arg := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,CollectorCheck.Report.agrees_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b,c,e⟩,u⟩,v⟩,l⟩,m⟩,_⟩,_⟩ := ok
  have seed : r.graph.seeds = [(r.cb,.formal 0),(r.arg,.formal 1)] := rfl
  refine ⟨?_,?_,?_⟩
  · intro o
    rw [forced,← Filtered.summary_exact]
    simp [Filtered.summary,seed,a,b]
  · funext o
    apply propext
    rw [forced,← Filtered.summary_exact]
    simp [Filtered.summary,seed,c,e,env,allow,projected,u,v]
  · funext o
    simp only [Source.output,projected,Source.survives,l,m]

theorem execution (ok : r.check = true) (cb arg : Row n) :
    r.source.Covers cb arg (r.forced cb arg r.result) := by
  obtain ⟨_,a,b⟩ := r.exact ok cb arg
  rw [a,b]
  exact r.source.sound cb arg

theorem principal (ok : r.check = true) (cb arg out : Row n)
    (hit : arg (raw (key r.source.trigger))) :
    r.source.Covers cb arg out ↔ ∀ o, r.forced cb arg r.result o → out o := by
  obtain ⟨_,a,b⟩ := r.exact ok cb arg
  rw [a,b]
  exact r.source.principal cb arg out
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 hit

end Report

/-! The compiler traverses the forwarding graph backwards, starting
    at the destination. An entry stands for a closure with its captures.
    Only explicit value forwarding contributes edges here. -/
namespace Transfer
open Components ScriptHandlerState
variable {V : Type} (g : Components.Graph) (seed : Nat → V → Prop)

structure Report where
  edges : Components.Graph
  ports : List Nat
  moves : List (Nat × Nat)

def Report.check (r : Report) :=
  r.ports.all fun i => r.ports.all fun j =>
    decide ((i = j ∨ (i,j) ∈ r.moves) ↔ j ∈ reachable r.edges i)

theorem Report.exact (r : Report) (ok : r.check = true) (i j : Nat)
    (a : i ∈ r.ports) (b : j ∈ r.ports) :
    (i = j ∨ (i,j) ∈ r.moves) ↔ Components.Path r.edges i j := by
  rw [←reach_exact]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok i a) j b)

def targets (dest : Nat) (value : V) :=
  ∃ src ∈ reachable g dest, seed src value

def Closed (t : Nat → V → Prop) :=
  (∀ i v, seed i v → t i v) ∧ ∀ i j, (i,j) ∈ g → ∀ v, t j v → t i v

theorem closed : Closed g seed (targets g seed) := by
  constructor
  · exact fun i v h => ⟨i,(reach_exact ..).mpr .refl,h⟩
  · rintro i j edge v ⟨s,path,h⟩
    have step : Components.Path g i j := .next .refl edge
    exact ⟨s,(reach_exact ..).mpr (step.trans ((reach_exact ..).mp path)),h⟩

theorem least (t : Nat → V → Prop) (ok : Closed g seed t) (dest : Nat) (v : V)
    (found : targets g seed dest v) : t dest v := by
  obtain ⟨s,p,h⟩ := found
  have propagate {i j} (path : Components.Path g i j) : t j v → t i v := by
    induction path with
    | refl => exact id
    | next _ e ih => exact fun mem => ih (ok.2 _ _ e _ mem)
  exact propagate ((reach_exact ..).mp p) (ok.1 _ _ h)

/-- Sources are read from the old vector even in a cyclic permutation.
    Each destination has all code alternatives required by the new value. -/
theorem reinstall {w : Nat} (ports : Fin w → Nat) (old : Args w V)
    (valid : ∀ i, targets g seed (ports i) (old i)) (pick : Fin w → Fin w)
    (route : ∀ i, ports (pick i) ∈ reachable g (ports i))
    (base : Nat) (cells : ScriptHandler.Cells V) (i : Fin w) :
    let current : Args w V := load base (store base cells (List.ofFn (fun j => old (pick j))))
    current i = old (pick i) ∧ targets g seed (ports i) (current i) := by
  dsimp only
  rw [reload]
  obtain ⟨src,path,h⟩ := valid (pick i)
  exact ⟨rfl,src,(reach_exact ..).mpr
    (((reach_exact ..).mp (route i)).trans ((reach_exact ..).mp path)),h⟩

namespace Report
open ScriptHandler
variable (r : Report)

def holds (initial : Nat → V → Prop) (dest : Nat) (v : V) :=
  ∃ src ∈ r.ports, (dest = src ∨ (dest,src) ∈ r.moves) ∧ initial src v

theorem holds_iff (ok : r.check = true) (initial : Nat → V → Prop)
    (i : Nat) (listed : i ∈ r.ports) (v : V) :
    r.holds initial i v ↔ targets r.edges (fun j x => j ∈ r.ports ∧ initial j x) i v := by
  constructor
  · rintro ⟨j,mem,step,h⟩
    exact ⟨j,(reach_exact ..).mpr ((r.exact ok i j listed mem).mp step),mem,h⟩
  · rintro ⟨j,path,mem,h⟩
    exact ⟨j,mem,(r.exact ok i j listed mem).mpr ((reach_exact ..).mp path),h⟩

/-- The same checked dispatch table applies after the VM copies the
    staged arguments, restores the suspended action and writes the reply.
    Subsequent shots and misses are compared as entire request trees. -/
theorem resume {w : Nat} {A B : Type} (ok : r.check = true)
    (initial : Nat → V → Prop) (ports : Fin w → Nat) (listed : ∀ i, ports i ∈ r.ports)
    (old : Args w V) (valid : ∀ i, r.holds initial (ports i) (old i))
    (pick : Fin w → Fin w)
    (route : ∀ i, ports i = ports (pick i) ∨ (ports i,ports (pick i)) ∈ r.moves)
    (h : ScriptHandlerState.Handler n w V A B) (t : Trace n A)
    (base : Nat) (body : Nat → Bool) (frozen live : Cells V) (reply : Nat) (x : V)
    (src : List Nat) (values : src.map live = List.ofFn (fun i => old (pick i)))
    (staging : ∀ i ∈ src, i < base ∨ base + src.length ≤ i)
    (apart : ∀ i : Fin w, body (base+i.val) = false) (inside : body reply = true) :
    let after := restart body frozen (copy base live src) reply x
    let current : Args w V := load base after
    (∀ i, current i = old (pick i) ∧ r.holds initial (ports i) (current i)) ∧
      after reply = x ∧ ScriptHandlerState.execute h base t after =
        ScriptHandlerState.run h t (fun i => old (pick i)) := by
  dsimp only
  have next := reinstall r.edges (fun j v => j ∈ r.ports ∧ initial j v) ports old
    (fun i => (r.holds_iff ok initial _ (listed i) _).mp (valid i)) pick
    (fun i => (reach_exact ..).mpr
      ((r.exact ok _ _ (listed i) (listed (pick i))).mp (route i))) base live
  have restore := restart_args base (fun i => old (pick i)) body frozen live reply x apart inside
  refine ⟨?_,?_,ScriptHandlerState.resume h base t body frozen live reply x src _
    values staging apart inside⟩
  · rw [staged src live base staging,values,restore.1]
    intro i
    have step := next i
    dsimp only at step
    rw [reload] at step
    exact ⟨rfl,(r.holds_iff ok initial _ (listed i) _).mpr step.2⟩
  · rw [staged src live base staging,values]
    exact restore.2.1
end Report
end Transfer
end Fresh.Effect.ScriptRows.CallbackState
