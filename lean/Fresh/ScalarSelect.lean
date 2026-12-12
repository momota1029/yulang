import Fresh.ScalarFeasible

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Fresh.Interval

structure Choice where
  route : Route
  output : Scalar
  witness : Named.Env

def Choice.view (k : Nat) (c : Choice) : Route × Ref k × Nat × Named.Env :=
  (c.route,c.output.ref,0,c.witness)

def view {k} (r : Result k) :=
  (r.route,r.report.answer.types.output,r.report.remaining,r.witness)

variable (g : Scc.Group) (s : Store) (b : Uses [])

def accept (x : Scc.Output) (r : Route) : Option Choice := do
  let c ← run (initial s) b r
  let w ← x.exports.solve (requests r)
  pure ⟨r,c,w⟩

theorem accepts (x : Scc.Output) (r a) (hit : accept s b x r = some a) :
    available x r = true := by
  simp only [accept,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,w,eq,_⟩ := hit
  exact Option.isSome_iff_exists.mpr ⟨w,eq⟩

theorem accept_eq (x : Scc.Output) (r) (mem : r ∈ b.routes) :
    (accept s b x r).map (Choice.view (client g s b).size) =
      ((client g s b).attempt x r).map view := by
  let e := client g s b
  cases h : e.attempt x r with
  | none =>
    cases v : accept s b x r with
    | none => rfl
    | some a =>
      have found := accepts _ _ _ _ _ v
      obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp found
      obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp v
      obtain ⟨q,n,u,l,i⟩ := (feasible g s b r mem).mp ⟨_,hc⟩
      have bad := (e.attempt_exact x r ⟨x,r,w,⟨u,n,e.body.ops⟩⟩).mpr ⟨q,n,u,w,l,i,ok,rfl⟩
      rw [h] at bad
      contradiction
  | some result =>
    obtain ⟨q,n,u,w,l,i,ok,rfl⟩ := (e.attempt_exact ..).mp h
    have sat := q.sound i (fun _ : Unit => .bottom) (fun _ => .bottom)
    obtain ⟨_,c,hc,eq⟩ := (lower g s b r mem _ _ _ ⟨q.focus,n⟩).mp ⟨q,l,rfl,sat⟩
    obtain ⟨_,_,_,_,out⟩ := q.solved i
    have focus : u.types.output = q.focus := by rw [out]
    obtain ⟨ty,left⟩ := Slot.mk.inj eq
    simp [accept,hc,ok,view,Choice.view,focus,ty,left]

def choose (x : Scc.Output) : Option Choice :=
  match (client g s b).prediction x with
  | .impossible => none
  | .fixed r => accept s b x r
  | .ambiguous => b.search x (accept s b x) []

def select : Option Choice := (Scc.Online.infer g).bind (choose g s b)

theorem search_eq {x} (found : Scc.Online.infer g = some x) :
    (b.search x (accept s b x) []).map (Choice.view (client g s b).size) =
      (b.search x ((client g s b).attempt x) []).map view := by
  have ok r a (h : (client g s b).attempt x r = some a) : available x r = true := by
    obtain ⟨_,_,_,w,_,_,eq,_⟩ := ((client g s b).attempt_exact ..).mp h
    exact Option.isSome_iff_exists.mpr ⟨w,eq⟩
  rw [Uses.search_eq found _ (accepts s b x),Uses.search_eq found _ ok]
  suffices all : ∀ rs : List Route, rs ⊆ b.routes →
      (rs.findSome? (accept s b x)).map (Choice.view (client g s b).size) =
        (rs.findSome? ((client g s b).attempt x)).map view from all _ (List.Subset.refl _)
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro sub
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    have eq := accept_eq g s b x r mem
    rw [List.findSome?_cons,List.findSome?_cons]
    cases h : accept s b x r <;> cases l : (client g s b).attempt x r <;>
      rw [h,l] at eq <;> first | contradiction | exact ih rest | exact eq

theorem select_eq :
    (select g s b).map (Choice.view (client g s b).size) =
      (client g s b).infer.head?.map view := by
  let e := client g s b
  rw [← Block.firstResult_eq,← Block.selectResult_eq,select,Block.selectResult]
  change _ = ((Scc.Online.infer g).bind e.decideRoute).map view
  cases found : Scc.Online.infer g with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,choose,Block.decideRoute]
    cases h : (client g s b).prediction x with
    | impossible => rfl
    | fixed r => exact accept_eq g s b x r (Uses.predicted h)
    | ambiguous => exact search_eq g s b found

theorem rejected : select g s b = none ↔ ¬ (client g s b).HasSolution := by
  rw [← Block.failed,← List.head?_eq_none_iff]
  have eq := select_eq g s b
  cases h : select g s b <;> cases l : (client g s b).infer.head? <;> simp_all

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
