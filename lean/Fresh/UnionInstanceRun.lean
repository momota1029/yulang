import Fresh.UnionInstances

/-! No resolver runs in the target machine. A recursive call goes to
    another concrete entry in the same finite image. -/
namespace Fresh.Interval.UnionFlow.Specialize

def drive (t : Table) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun pc v =>
    match t.read pc with
    | none => .stuck
    | some e => exec (invoke (drive t n)) (fun _ => v) e.code []

variable {m : Module} {b : Bank} {i : Nat}

theorem local_instance (sol : m.Solution (read b)) {s}
    (group : GroupTyped m.defs (m.deps.members i) (read b) s)
    (j a r) (call : localUse m.defs (m.deps.members i) (read b) s j a r) :
    read b j a r := by
  unfold localUse at call
  split at call
  next mem =>
    have dj := ((m.deps.members_exact i j).mp mem).1
    apply ((sol j dj).2 a r).mpr
    rw [Scc.Program.same_members mem]
    exact ⟨s,group,call⟩
  exact call

theorem route_step (ok : analyze m = some b) {f g}
    (ih : ∀ j ∈ (m.defs i).body.targets, Route b f g j) :
    Route b (fun i v => eval f (fun _ => v) (m.defs i).body)
      (fun pc v => match (load (build m b)).read pc with
        | none => .stuck
        | some e => exec (invoke g) (fun _ => v) e.code []) i := by
  intro q hit v out allowed
  have dec := declared ok hit
  have sol := (import_ok ok).2.2
  have offer : read b i (atom v.kind) (den out) :=
    ⟨q,hit,(entry_exact ..).mp ⟨out,allowed,fun _ => id⟩⟩
  obtain ⟨s,group,input,result⟩ := ((sol i dec).2 _ _).mp offer
  have env : Fits (start (m.defs i) v.kind) s [(m.defs i).param] (fun _ => v) := by
    intro j mem
    rw [List.mem_singleton] at mem
    subst j
    exact ⟨by simp [den,start,lookup,singleton],input _ rfl⟩
  have body := simulation_at (local_instance sol group)
    (group i (Scc.Program.self dec)) ih env
  simp only [lookup_entry,ite_eq_left dec,instanceOf,hit,Option.bind_some,
    allowed,Option.map_some,emitted,exec,bind_ok]
  exact body.sub fun k h => result k h.2

theorem routes_step (ok : analyze m = some b) {f g} (ih : Routes b f g) :
    Routes b (fun i v => eval f (fun _ => v) (m.defs i).body)
      (fun pc v => match (load (build m b)).read pc with
        | none => .stuck
        | some e => exec (invoke g) (fun _ => v) e.code []) := by
  exact fun _ => route_step ok (fun j _ => ih j)

theorem routes (ok : analyze m = some b) (n : Nat) :
    Routes b (run m.defs n) (drive (load (build m b)) n) := by
  induction n with
  | zero => intro _ _ _ _ _ _; exact ⟨rfl,trivial⟩
  | succ n ih => exact routes_step ok ih

theorem access {a e}
    (entry : (load (build m b)).read (key i a) = some e) :
    ∃ q out, b i = some q ∧ enter q a = some out ∧ e.returns = atoms.filter out := by
  rw [lookup_entry] at entry
  split at entry
  · obtain ⟨out,h,rfl⟩ := Option.map_eq_some_iff.mp entry
    obtain ⟨q,hit,input⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨q,out,hit,input,rfl⟩
  contradiction

theorem compiled {file} (ok : compile m = some file) {a e}
    (entry : (load file).read (key i a) = some e) (n : Nat) (v : Value) (arg : v.kind = a) :
    drive (load file) n (key i a) v = run m.defs n i v ∧
    (drive (load file) n (key i a) v).Safe (fun k => k ∈ e.returns) := by
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨q,out,hit,input,ret⟩ := access entry
  subst a
  obtain ⟨eq,safe⟩ := routes h n i q hit v out input
  rw [eq,ret]
  exact ⟨rfl,widen safe (fun k x => List.mem_filter.mpr ⟨all k,x⟩)⟩

end Fresh.Interval.UnionFlow.Specialize
