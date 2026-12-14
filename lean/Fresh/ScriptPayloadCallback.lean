import Fresh.ScriptFreshCallback

/-! §5.2–5.5. The reply uses the old callback. The successor has
    already captured the current request's payload, including when a
    new request interrupts evaluation of the reply. -/
namespace Fresh.Effect.ScriptRows.FreshCallback.Payload
open CollectorCheck StateRows
variable {n : Nat} (d : CallbackState.Source)
abbrev Step (n : Nat) := Nat → Post n Nat

def eval (post : Step n) : Nat → Trace n Nat → Trace n Nat → Trace n (Option Nat)
  | 0, _, _ => .ret none
  | _+1, _, .ret v => .ret (some v)
  | m+1, f, .ask o x k =>
    if o = raw (key d.trigger) then eval post m (f.bind (post x)) (f.bind k)
    else if o = raw (key d.answer) then eval post m f (k d.value)
    else .ask o x fun a => eval post m f (k a)

def machine (post : Step n) (seed : Trace n Nat) :
    Nat → List Nat → Trace n Nat → Trace n (Option Nat)
  | 0, _, _ => .ret none
  | _+1, _, .ret v => .ret (some v)
  | m+1, xs, .ask o x k =>
    if o = raw (key d.trigger) then
      let reply := enter seed (xs.map post) []
      machine post seed m (x :: xs) (reply.bind k)
    else if o = raw (key d.answer) then machine post seed m xs (k d.value)
    else .ask o x fun a => machine post seed m xs (k a)

theorem correspondence (post : Step n) (seed : Trace n Nat) (m : Nat)
    (xs : List Nat) (t : Trace n Nat) :
    machine d post seed m xs t = eval d post m (source seed (xs.map post)) t := by
  induction m generalizing xs t with
  | zero => rfl
  | succ m ih =>
    cases t with
    | ret => rfl
    | ask o x k =>
      rw [machine,eval]
      split
      · simp only [execute,unwind,ih,List.map_cons,source]
      · split
        · exact ih _ _
        · exact congrArg (Trace.ask o x) (funext fun a => ih xs (k a))

def run (post : Step n) (seed t : Trace n Nat) (m : Nat) :=
  Collect.moveMarks release
    (machine d (fun x a => Collect.moveMarks (admit d.callback) (post x a))
      (Collect.moveMarks (admit d.callback) seed) m [] (Collect.moveMarks (admit d.action) t))

def Covers (post : Step n) (cb arg out : Row n) :=
  ∀ seed t m, safe cb seed → safe arg t → safe out (run d post seed t m)

/-- The row premise for the post-processing is the recursive callback
    constraint. It is immediate for a total pure arithmetic expression. -/
theorem sound (post : Step n) (cb arg : Row n) (hp : ∀ x a, safe cb (post x a)) :
    Covers d post cb arg (d.output cb arg) := by
  intro seed t m hf ht
  let inside : Row (n+1) := fun o => ∃ x,
    (cb x ∧ admit d.callback x = o) ∨ (arg x ∧ admit d.action x = o)
  let next : Step (n+1) := fun x a => Collect.moveMarks (admit d.callback) (post x a)
  have lift (p : Permission) (q : Row n) (u : Trace n Nat) (ok : safe q u)
      (use : ∀ x, q x → inside (admit p x)) : safe inside (Collect.moveMarks (admit p) u) := by
    induction u with
    | ret => trivial
    | ask _ _ _ ih => exact ⟨use _ ok.1, fun a => ih a (ok.2 a)⟩
  have stage (u : Trace n Nat) (ok : safe cb u) :=
    lift d.callback cb u ok fun x h => ⟨x,.inl ⟨h,rfl⟩⟩
  have go (f u : Trace (n+1) Nat) (ready : safe inside f) (hu : safe inside u) :
      safe (d.output cb arg) (Collect.moveMarks release (eval d next m f u)) := by
    induction m generalizing f u with
    | zero => trivial
    | succ m ih =>
      cases u with
      | ret => trivial
      | ask o x k =>
        rw [eval]
        split
        · exact ih _ _ (sequence ready (fun a => stage _ (hp x a))) (sequence ready hu.2)
        · rename_i miss
          split
          · exact ih _ _ ready (hu.2 _)
          · rename_i other
            refine ⟨?_,fun a => ih _ _ ready (hu.2 a)⟩
            obtain ⟨y, ⟨mem,rfl⟩ | ⟨mem,rfl⟩⟩ := hu.1
            · rw [release_admit]
              exact .inl ⟨mem,(d.pass ..).mpr ⟨miss,other⟩⟩
            · rw [release_admit]
              exact .inr ⟨mem,(d.pass ..).mpr ⟨miss,other⟩⟩
  rw [run,correspondence]
  exact go _ _ (stage _ hf) (lift d.action arg t ht fun x h => ⟨x,.inr ⟨h,rfl⟩⟩)

theorem principal (r : CallbackState.Report) (ok : r.check = true)
    (post : Step n) (cb arg out : Row n) (hp : ∀ x a, safe cb (post x a))
    (hit : arg (raw (key r.source.trigger))) :
    Covers r.source post cb arg out ↔ ∀ o, r.forced cb arg r.result o → out o := by
  obtain ⟨_,a,b⟩ := r.exact ok cb arg
  rw [a,b]
  have allowed : r.source.action.allows (key r.source.trigger) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  constructor
  · intro all o h
    rcases h with ⟨mem,left⟩ | ⟨mem,left⟩
    · obtain ⟨p,q⟩ := (r.source.pass ..).mp left
      have t := all (.ask o 0 .ret) (.ask (raw (key r.source.trigger)) 0 .ret) 2
        ⟨mem,fun _ => trivial⟩ ⟨hit,fun _ => trivial⟩
      rw [run,correspondence,List.map_nil,source,Collect.moveMarks,Collect.moveMarks,
        (admit_raw ..).mpr ⟨rfl,allowed⟩, eval,ite_eq_left rfl,Trace.bind,Trace.bind,eval,
        ite_eq_right p,ite_eq_right q,Collect.moveMarks,release_admit] at t
      exact t.1
    · obtain ⟨p,q⟩ := (r.source.pass ..).mp left
      have t := all (.ret 0) (.ask o 0 .ret) 1 trivial ⟨mem,fun _ => trivial⟩
      rw [run,correspondence,List.map_nil,source,Collect.moveMarks,Collect.moveMarks,
        eval,ite_eq_right p,ite_eq_right q,
        Collect.moveMarks,release_admit] at t
      exact t.1
  · intro incl f t m hf ht
    exact (sound r.source post cb arg hp f t m hf ht).mono incl (fun _ => id)

/-- A scalar payload in addition to the previous callback. The first
    move is the Set before Make. The second operand of the addition
    lives in the caller window across the recursive Invoke. -/
structure Image where
  layout : Layout
  payload : Nat
  staged : Nat
  operand : Nat
  result : Nat
  output : Nat

namespace Image
variable (im : Image) {V : Type}

def check :=
  im.layout.check && decide (im.payload ≠ im.layout.parent ∧ im.staged ≠ im.layout.parent ∧
    im.operand ≠ im.result ∧ (im.layout.destination ≤ im.result ∧ im.result < im.layout.limit ∧
      im.layout.destination ≤ im.output ∧ im.output < im.layout.limit) ∧
    im.layout.destination ≤ im.operand ∧ im.operand < im.layout.limit ∧
    ∃ i ∈ List.range im.layout.sources.length,
      im.layout.sources[i]? = some im.staged ∧ im.layout.start + i = im.operand)

def capture (old : ScriptHandler.Cells V) : ScriptHandler.Cells V :=
  fun i => if i = im.staged then old im.payload else old i

def owns (i : Nat) := decide (im.layout.destination ≤ i ∧ i < im.layout.limit)

theorem restore (ok : im.check = true) (old live final : ScriptHandler.Cells V)
    (blank : V) (output : Nat) :
    let caller := im.layout.open (im.capture old) live
    let input := ScriptCall.invoke im.owns blank caller
      [(im.layout.destination,im.layout.recursiveArgument)]
    let back := ScriptCall.deliver im.owns caller final output im.result
    input im.layout.destination = old im.layout.parent ∧
      back im.operand = old im.payload ∧ back im.result = final output := by
  obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,diff,neq,_,lo,hi,i,m,h,eq⟩ := of_decide_eq_true rest
  have keep : im.owns im.operand = true := by simp [owns,lo,hi]
  have lt := List.mem_range.mp m
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at h
  refine ⟨(im.layout.invoke valid _ live blank).trans (ite_eq_right (Ne.symm diff)),?_,?_⟩
  · simp only [ScriptCall.deliver,ScriptHandler.restart,keep,
      ite_eq_right neq,ite_true]
    rw [Layout.open,← eq,ScriptHandlerState.field _ _ _ _ (by simpa using lt),List.getElem_map,h]
    simp [capture]
  · simp [ScriptCall.deliver,ScriptHandler.restart]

/-- The remaining cells are arbitrary. In particular the second shot
    may see different registers outside the private window. -/
structure Memory where
  old : ScriptHandler.Cells Nat
  live : ScriptHandler.Cells Nat
  final : ScriptHandler.Cells Nat

def add (mem : Nat → Nat → Memory) (x a : Nat) : Trace n Nat :=
  let r := mem x a
  let old := fun i => if i = im.payload then x else r.old i
  let final := fun i => if i = im.output then a else r.final i
  let caller := im.layout.open (im.capture old) r.live
  let back := ScriptCall.deliver im.owns caller final im.output im.result
  .ret (back im.result + back im.operand)

theorem add_eq (valid : im.check = true) (mem : Nat → Nat → Memory) :
    im.add (n := n) mem = fun x a => .ret (a+x) := by
  funext x a
  have restore := im.restore valid
    (fun i => if i = im.payload then x else (mem x a).old i)
    (mem x a).live
    (fun i => if i = im.output then a else (mem x a).final i) 0 im.output
  simp only [add,restore.2.1,restore.2.2,ite_true]

/-- The result of the graph, the checked registers used on return,
    and evaluation of the two clauses. The trigger premise is needed
    for the lower bound on the callback row. -/
theorem exact (valid : im.check = true) (r : CallbackState.Report) (ok : r.check = true)
    (mem : Nat → Nat → Memory) (cb arg out : Row n) (hit : arg (raw (key r.source.trigger))) :
    (Covers r.source (im.add mem) cb arg out ↔ ∀ o, r.forced cb arg r.result o → out o) ∧
    (∀ (seed t : Trace n Nat) m,
      run r.source (im.add mem) seed t m =
        Collect.moveMarks release (eval r.source (fun x a => .ret (a+x)) m
          (Collect.moveMarks (admit r.source.callback) seed)
          (Collect.moveMarks (admit r.source.action) t))) := by
  rw [im.add_eq valid mem]
  refine ⟨principal r ok _ cb arg out (fun _ _ => True.intro) hit, ?_⟩
  intro seed t m
  rw [run,correspondence]
  rfl

end Image
end Fresh.Effect.ScriptRows.FreshCallback.Payload
