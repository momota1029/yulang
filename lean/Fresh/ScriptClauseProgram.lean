import Fresh.ScriptClauseTerm

/-! §5.2–5.5. One resolved shallow catch in an open inference context.
    Code indices name the ports of their expressions. The checker derives
    all local sends and calls of k, including those inside guards. -/
namespace Fresh.Effect.ScriptRows.Clauses
open OpenRecord
variable {Γ A B α κ : Type} {n : Nat}

structure Head where
  key : Key
  pattern : Pattern
  guard : Option Nat
  body : Nat

structure Program (Γ A B : Type) where
  action : Term Empty Empty Γ A
  value : Term Empty Empty (Γ × A) B
  guard : Nat → Term Nat A (Γ × Nat) Bool
  body : Nat → Term Nat A (Γ × Nat) B
  ops : List Head
  start : Nat
  normal : Nat
  result : Nat

namespace Program
variable (p : Program Γ A B)

def clause (a : Head) : Clause :=
  ⟨a.key, a.pattern, a.guard, a.body, (p.body a.body).scan.sites a.body ++
    a.guard.toList.flatMap fun g => (p.guard g).scan.sites g⟩

def table : Table := ⟨p.start,p.normal,p.ops.map p.clause,p.result⟩

def seeds :=
  p.action.scan.seeds p.start ++ p.value.scan.seeds p.normal ++
    p.ops.flatMap fun a => (p.body a.body).scan.seeds a.body ++
      a.guard.toList.flatMap fun g => (p.guard g).scan.seeds g

def code (env : Γ) : Code n A B where
  value x := p.value.eval (env,x)
  guard g x k := (p.guard g).run k (env,x)
  body b x k := (p.body b).run k (env,x)

def run (env : Γ) : Trace n B := (p.code env).run p.table (p.action.eval env)

theorem checked (env : Γ) {r : Nat → Row n} (h : SeedsAt p.seeds r) :
    (p.action.eval env).Fits (r p.table.action) (fun _ => True) ∧
    (p.code env).Checked p.table r (fun _ => True) (fun _ => True) := by
  refine ⟨p.action.evaluated env (h.sub fun _ m =>
    List.mem_append_left _ (List.mem_append_left _ m)), ?_, ?_⟩
  · exact fun x _ => p.value.evaluated (env,x) (h.sub fun _ m =>
      List.mem_append_left _ (List.mem_append_right _ m))
  intro a mem x k _ calls
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp mem
  have localSeeds := h.sub (l' := (p.body b.body).scan.seeds b.body ++
      b.guard.toList.flatMap fun g => (p.guard g).scan.seeds g)
    (fun _ m => List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,bm,m⟩))
  constructor
  · exact (p.body b.body).sound _ k (Uses.safe
      (localSeeds.sub fun _ m => List.mem_append_left _ m)
      (fun j m => calls j (List.mem_append_left _ m))) (env,x)
  · intro g eq
    have used : g ∈ b.guard.toList := by change b.guard = some g at eq; simp [eq]
    exact (p.guard g).sound _ k (Uses.safe
      (localSeeds.sub fun _ m =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,used,m⟩))
      (fun j m => calls j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,used,m⟩)))) (env,x)

variable (ts : List Table) (base : Context α)
    [DecidableEq κ] (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)

def attach : Context α :=
  { base with observe := p.result, rows := { base.rows with seeds := p.seeds ++ base.rows.seeds } }

def infer [DecidableEq α] :=
  Clauses.infer (p.table :: ts) (p.attach base) e need src allow

/-- Local operations are emitted at zero weight. Only callback and
    captured atoms can be restricted by the caller's permissions. -/
theorem emitted (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o)) :
    SeedsAt p.seeds ((graph (p.table :: ts) (p.attach base) e need src).trace allow ρ) := by
  let g := graph (p.table :: ts) (p.attach base) e need src
  intro i key m
  have seed : (i,Atom.operation key) ∈ g.seeds := List.mem_append_left _ m
  have ok := (g.admissible allow ρ).1 i (.operation key) seed _ (declared key)
  rwa [(admit_raw ..).mpr ⟨rfl,localOp key⟩] at ok

variable [DecidableEq α]

theorem inferred {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : p.infer ts base e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    (p.run env).Fits (fun z => upper (release z)) (fun _ => True) := by
  obtain ⟨act,checked⟩ := p.checked env (p.emitted ts base e need src allow ρ localOp declared)
  exact handled _ _ _ _ _ _ ρ built offer p.table (.head _) rfl
    (p.code env) (p.action.eval env) checked act

/-- With no external computations in Term, an operation remains
    observable exactly when its own key is absent from its exclusions.
    A nonempty symbolic summary may therefore denote the empty row. -/
def residualKeys (summary : List (Atom × List Key)) : List Key :=
  summary.filterMap fun s => match s.1 with
    | .operation key => if key ∈ s.2 then none else some key
    | _ => none

def localRows : Atom → Row n := Atom.eval (fun _ _ => False) (fun _ _ => False)

theorem residual_exact (summary : List (Atom × List Key)) (upper : Row n) :
    OpenRecord.Fits summary localRows upper ↔ ∀ k ∈ residualKeys summary, upper (raw k) := by
  constructor
  · intro h k m
    obtain ⟨⟨a,denied⟩,hit,eq⟩ := List.mem_filterMap.mp m
    cases a with
    | formal | captured => contradiction
    | operation op =>
      by_cases blocked : op ∈ denied
      · simp [blocked] at eq
      · simp [blocked] at eq
        subst k
        refine h _ ⟨(.operation op,denied),hit,rfl,?_⟩
        intro j mj same
        have eq : op = j := congrArg Mark.key same
        exact blocked (eq.symm ▸ mj)
  · rintro h x ⟨⟨a,denied⟩,hit,m,pass⟩
    cases a with
    | formal | captured => contradiction
    | operation op =>
      change x = raw op at m
      subst x
      have absent : op ∉ denied := fun mem => pass op mem rfl
      exact h op (List.mem_filterMap.mpr ⟨(.operation op,denied),hit,by simp [absent]⟩)

def operations := (p.infer ts base e need src allow).map fun report => residualKeys report.rows

theorem localOffer {report : Report α}
    (found : Clauses.infer ts base e need src allow = some report) :
    ∃ x y, report.Offers x y (localRows (n := n))
      (fun z => ∃ k ∈ residualKeys report.rows, z = raw k) := by
  have some : (Clauses.infer ts base e need src allow).isSome = true := by rw [found]; rfl
  obtain ⟨x,y,_,typed⟩ :=
    (accepted_iff ts base e need src allow (localRows (n := n))).mp some
  obtain ⟨r,eq,offers⟩ := (principal _ _ _ _ _ _ _ _ _ _).mpr typed
  have same : report = r := Option.some.inj (found.symm.trans eq)
  subst r
  exact ⟨x,y,offers.1,(residual_exact ..).mpr fun k m => ⟨k,m,rfl⟩⟩

/-- Read the upper bound directly from the public inference result,
    without an assignment of auxiliary value or row variables. -/
theorem bound {keys : List Key}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (built : p.operations ts base e need src allow = some keys) (env : Γ) :
    (p.run (n := n+1) env).Fits (fun z => ∃ k ∈ keys, release z = raw k) (fun _ => True) := by
  obtain ⟨report,found,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨_,_,upper⟩ := localOffer (n := n) _ _ _ _ _ _ found
  exact p.inferred ts base e need src allow localRows localOp (fun _ => rfl) found upper env

/-- No hypotheses about action, guard, value or operation body behavior.
    A successful empty residual rules out any first request. -/
theorem closed
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (built : p.operations ts base e need src allow = some []) (env : Γ) :
    ∃ v, p.run (n := n+1) env = .ret v := by
  have safe := p.bound (n := n) ts base e need src allow localOp built env
  cases h : p.run (n := n+1) env with
  | ret v => exact ⟨v,rfl⟩
  | ask o x k =>
    rw [h] at safe
    obtain ⟨_,m,_⟩ := safe.1
    contradiction

end Program
end Fresh.Effect.ScriptRows.Clauses
