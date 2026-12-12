import Fresh.NominalValue

/-! Ordered dispatch. Every runtime constructor selects a checked arm.
    Every invocation is inside the input domain collected before the
    chosen closure was specialized. -/
namespace Fresh.Effect.Branch.Nominal
variable {n : Nat}

def Body.run : Body n → Datum n → Run n
  | .ignore x,_ => x.run {}
  | .read x,.data v => x.run (({} : Store n).put v)
  | .call x,.fn g => (x.run {}).bind (Escape.invoke g)
  | _,_ => .ret none

def dispatch (rs : Rows n) : Result n → Run n
  | some (k,v) =>
    match select rs k with
    | some r => r.body.run v
    | none => .ret none
  | none => .ret none

def Source.run (x : Source n) := x.subject.run.bind (dispatch x.rows)

theorem Info.includes {a : Info n} {i s} (m : (i,s) ∈ a.functions) :
    s.Below (a.calls i) := by
  constructor <;> intro v mem <;> exact List.mem_flatMap.mpr ⟨_,m,by simp [mem]⟩

theorem Check.safe {d u} {a : Info n} {r s rs v} (ok : Check d a r s)
    (g : Gather d rs u) (m : r ∈ rs) (p : Holds d u a r.key v) : s.OK (r.body.run v) := by
  have init : Valid (n := n) {} {} := by simp [Valid]
  cases ok with
  | ignore t => exact Term.safety _ t init
  | read key no ty =>
    cases p with
    | null h => cases h.symm.trans key
    | data h mem hit =>
      cases Option.some.inj (Option.some.inj (h.symm.trans key))
      exact Term.safety _ ty (init.put (List.mem_flatMap.mpr ⟨_,mem,by simp [hit]⟩))
    | fn h mem _ =>
      cases Option.some.inj (Option.some.inj (h.symm.trans key))
      exact False.elim (no _ mem)
  | call key no ty =>
    cases p with
    | null h => cases h.symm.trans key
    | data h mem _ =>
      cases Option.some.inj (Option.some.inj (h.symm.trans key))
      exact False.elim (no _ mem)
    | fn h mem good =>
      cases Option.some.inj (Option.some.inj (h.symm.trans key))
      rw [Body.run]
      apply (Term.safety _ ty init).seq
      intro v hit
      exact (good v (g.called m key ty _ hit)).weaken (Info.includes mem)

theorem Arms.member {d} {a : Info n} {r s rs} (ok : Arms d a rs s) (m : r ∈ rs) :
    ∃ t, Check d a r t ∧ t.Below s := by
  induction ok with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|rest
    · exact ⟨_,h,fun _ => List.mem_append_left _,fun _ => List.mem_append_left _⟩
    · obtain ⟨_,t,inc⟩ := ih rest
      exact ⟨_,t,fun _ e => List.mem_append_right _ (inc.1 _ e),
        fun _ e => List.mem_append_right _ (inc.2 _ e)⟩

theorem safety {x : Source n} {s} (ty : x.Typing s) : s.OK x.run := by
  obtain ⟨_,cov,u,a,b,g,h,arms,rfl⟩ := ty
  have step : ∀ z, Post x.decl u a z → b.OK (dispatch x.rows z) := by
    rintro _ ⟨k,v,rfl,p⟩
    have key : ∃ i, x.decl.field k = some i := by cases p <;> exact ⟨_,by assumption⟩
    obtain ⟨_,e⟩ := key
    obtain ⟨r,m,hit,rfl⟩ := cov.lookup e
    obtain ⟨_,ok,inc⟩ := arms.member m
    rw [dispatch,hit]
    exact (ok.safe g m p).weaken inc
  exact (Trace.Fits.bind h.safe step).mono (fun _ e => List.mem_append.mpr (Or.symm e))
    (fun _ => id)

theorem pure {x : Source n} {s} (ok : x.infer = some s) (row : s.row = []) :
    ∃ v, x.run = .ret (some v) ∧ point v ∈ s.vals :=
  (safety ((exact ..).mp ok)).closed row

end Fresh.Effect.Branch.Nominal
