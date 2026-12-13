import Fresh.RigidRow

/-! The run field of ref E A. The sole operation carries the updater.
    A lexical return is a separate channel so it cannot be mistaken
    for a normal write or an operation of the same textual name. -/
namespace Fresh.Effect.Branch.Ref
variable {n : Nat}

abbrev Callback (n : Nat) := Value → Trace n (Except Value (Option Value))

structure Request (n : Nat) where
  target : Mark n
  update : Callback n

structure Reference (n : Nat) where
  run : Callback n → Request n

def make (o : Mark n) : Reference n := ⟨fun f => ⟨o,f⟩⟩

def Preserves (d : Domain) (F : Row n) (exit : Value → Prop) (f : Callback n) :=
  ∀ v, point v ∈ d → (f v).Fits F (fun
    | .error x => exit x
    | .ok a => ∃ w, a = some w ∧ point w ∈ d)

def Reference.Valid (r : Reference n) (E : Events n) (d : Domain) :=
  ∀ (F : Row n) (exit : Value → Prop) (f : Callback n), Preserves d F exit f →
    (r.run f).target ∈ E ∧ Preserves d F exit (r.run f).update

/-- The declared row is E plus the quantified callback row. -/
def construct (o : Mark n) (E : Events n) :=
  (Open.Eff.plus (.fixed [⟨o,[]⟩]) (.var 0)).check ⟨E,[0]⟩

theorem construction (o : Mark n) (E d) : construct o E = true ↔ (make o).Valid E d := by
  have eq : construct o E = true ↔ o ∈ E := by simp [construct,Open.Eff.check]
  rw [eq]
  constructor
  · exact fun h _ _ _ f => ⟨h,f⟩
  · intro h
    have idOK : Preserves (n := n) d (fun _ => False) (fun _ => False)
        (fun v => .ret (.ok (some v))) := fun _ m => ⟨_,rfl,m⟩
    exact (h _ _ _ idOK).1

theorem projected {r : Reference n} {E d} (ok : r.Valid E d)
    {F exit f} (p : Preserves d F exit f) :
    (r.run f).target ∈ E ∧ Preserves d F exit (r.run f).update := ok F exit f p

/-- A successful write returns unit. Early return retains the old
    state. Any suspension in the callback still precedes the write. -/
abbrev Answer := Option (Value × Except Value Unit)

def finish (old : Value) : Except Value (Option Value) → Trace n Answer
  | .ok (some v) => .ret (some (v,.ok ()))
  | .ok none => .ret none
  | .error v => .ret (some (old,.error v))

def handle (o : Mark n) (req : Request n) (old : Value) : Trace n Answer :=
  if req.target = o then (req.update old).bind (finish old) else .ret none

def Safe (d : Domain) (exit : Value → Prop) (a : Answer) :=
  ∃ v r, a = some (v,r) ∧ point v ∈ d ∧ match r with
    | .ok _ => True
    | .error x => exit x

theorem handled {r : Reference n} {o d} (ok : r.Valid [o] d)
    {F exit f} (p : Preserves d F exit f) {old} (m : point old ∈ d) :
    (handle o (r.run f) old).Fits F (Safe d exit) := by
  obtain ⟨target,good⟩ := projected ok p
  rw [handle,ite_eq_left (List.mem_singleton.mp target)]
  apply Trace.Fits.mono (Trace.Fits.bind (good old m)
    (b := F) (Q := Safe d exit) ?_) (fun _ h => h.elim id id) (fun _ => id)
  rintro (x|v) t
  · exact ⟨_,_,rfl,m,t⟩
  · obtain ⟨_,rfl,mem⟩ := t
    exact ⟨_,_,rfl,mem,trivial⟩

def read : Callback n := fun v => .ret (.error v)

def sub : Answer → Run n
  | some (_,.error v) => .ret (some v)
  | _ => .ret none

def get (o : Mark n) (r : Reference n) (v : Value) := (handle o (r.run read) v).bind sub

theorem read_valid (d) : Preserves (n := n) d (fun _ => False) (fun v => point v ∈ d) read :=
  fun _ m => m

theorem get_exact (o : Mark n) (v) : get o (make o) v = .ret (some v) := by
  simp [get,handle,make,read,Trace.bind,finish,sub]

/-- Reading the old value requires a stronger property than preservation
    of its type. A normal unit result cannot supply the payload of a read. -/
theorem get_iff (o : Mark n) (r : Reference n) (v) :
    get o r v = .ret (some v) ↔
      (r.run read).target = o ∧ (r.run read).update v = .ret (.error v) := by
  unfold get handle
  by_cases eq : (r.run read).target = o
  · rw [ite_eq_left eq, and_iff_right eq]
    cases (r.run read).update v with
    | ask => simp [Trace.bind]
    | ret a =>
      cases a with
      | error => simp [Trace.bind,finish,sub]
      | ok a => cases a <;> simp [Trace.bind,finish,sub]
  · simp [eq,Trace.bind,sub]

/-- A field may ignore the supplied function and preserve the old
    value. Even quantifying over every row and exit permits this. -/
theorem valid_without_read (o : Mark n) :
    ∃ r : Reference n, (∀ d, r.Valid [o] d) ∧ ∀ v, get o r v = .ret none := by
  refine ⟨⟨fun _ => ⟨o,fun x => .ret (.ok (some x))⟩⟩,?_,?_⟩
  · exact fun _ _ _ _ _ => ⟨List.mem_singleton_self _,fun _ m => ⟨_,rfl,m⟩⟩
  · intro v
    simp [get,handle,Trace.bind,finish,sub]

def wrap (f : Value → Run n) : Callback n :=
  fun v => (f v).bind fun a => .ret (.ok a)

theorem wrap_valid {d F} {f : Value → Run n}
    (h : ∀ v, point v ∈ d → (Summary.mk d F).OK (f v)) :
    Preserves d (denotes F) (fun _ => False) (wrap f) := by
  intro v m
  exact Trace.Fits.mono (Trace.Fits.bind (h v m) (b := denotes F)
    (Q := fun a : Except Value (Option Value) => match a with
      | .error _ => False
      | .ok a => ∃ w, a = some w ∧ point w ∈ d)
    (f := fun a => .ret (.ok a)) (fun _ h => h)) (fun _ h => h.elim id id) (fun _ => id)

def next : Answer → Run n
  | some (v,.ok ()) => .ret (some v)
  | _ => .ret none

def update (o : Mark n) (r : Reference n) (f : Value → Run n) (v) :=
  (handle o (r.run (wrap f)) v).bind next

theorem update_exact (o : Mark n) (f v) : update o (make o) f v = f v := by
  simp only [update,handle,make,ite_true,wrap,Trace.assoc,Trace.bind]
  have h : (fun a : Option Value => (finish (n := n) v (.ok a)).bind next) = Trace.ret := by
    funext a; cases a <;> rfl
  rw [h,Trace.bind_ret]

end Fresh.Effect.Branch.Ref
